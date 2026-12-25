module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.HSInf
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.AtTopGe

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub RadialMetricAction

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι : Type} [Fintype ι]
namespace SubAntiAntitoneCastSuccLeSuccData
variable (C : M.SubAntiAntitoneCastSuccLeSuccData)

theorem framePreLow_2 (S : Fin C.n → M.Sub ι) :
    rank (M := C.grImpl) (C.framePre S) = ∑ j, (rank (S j ⊓ C.up ι j) - rank (S j ⊓ C.low ι j)) := by
  simp only [framePreLow, cellEqFIff]

theorem framePreSumSubDistrib {S S' : Fin C.n → M.Sub ι} (h : ∀ j, S' j ≤ S j) :
    rank (M := C.grImpl) (C.framePre S) - rank (M := C.grImpl) (C.framePre S') ≤ ∑ j, (rank (S j) - rank (S' j)) := by
  rw [framePreLow_2, framePreLow_2, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h₁ := RealValuedLattice.subLeAdd (C.up ι j) (h j)
  have h₂ := powLePowLeftSuccLeSuccLe (inf_le_inf_right (C.low ι j) (h j))
  simp only [subCardEq, inf_comm (C.up ι j)] at h₁
  linarith

theorem subFramePre (c : Fin C.n → ℝ) (y : M.F) :
    IsL2Filtration (L := C.grImpl.Sub Unit) fun a => C.framePre fun j => y.step (a + c j) := by
  refine L2Filtration.antitoneAnti_2 (fun j => y.shift (-c j))
    (fun a b h => C.framePreBound fun j => C.cellBound j (y.anti (by linarith)))
    (fun a b h => ?_) (fun a => ?_) fun a => ?_
  · simpa [subCardEq] using C.framePreSumSubDistrib fun j => y.anti (by linarith : a + c j ≤ b + c j)
  · simpa [subCardEq, C.framePreEqBot, rank_bot] using
      C.framePreSumSubDistrib (S := fun j => y.step (a + c j)) (S' := fun _ => ⊥) fun j => bot_le
  · simpa [subCardEq, C.framePreEqTop, ArithmeticProofFramework.totalRank] using
      C.framePreSumSubDistrib (S' := fun j => y.step (a + c j)) (S := fun _ => ⊤) fun j => le_top

def mvPolynomialPolynomial_2 (c : Fin C.n → ℝ) (y : M.F) : C.grImpl.F := L2Filtration.ofIsL2Filtration _ (C.subFramePre c y)
theorem stepEqFramePre (c : Fin C.n → ℝ) (y : M.F) (a : ℝ) : (C.mvPolynomialPolynomial_2 c y).step a = C.framePre fun j => y.step (a + c j) := rfl
theorem stepConditionEqStep (y : M.F) (a : ℝ) : (C.stepCondition_4 y).step a = C.subInProof_32 Unit (y.step a) := rfl
theorem lBound (y : M.F) : C.mvPolynomialPolynomial_2 0 y = C.stepCondition_4 y := by
  ext1
  funext a
  simp [stepEqFramePre, stepConditionEqStep, framePreIdentity_2]
theorem stepConditionIdentity_3 (t : ℝ≥0) (y : M.F) : C.stepCondition_4 (t • y) = t • C.stepCondition_4 y := L2Filtration.lipschitzWithMkOneEq _ _ _ t y
theorem stepConditionIdentity_5 (y : M.F) : (C.stepCondition_4 y).firstMoment = y.firstMoment := L2Filtration.measurableSndEq _ _ _ y
theorem stepConditionIdentity_2 (y : M.F) : (C.stepCondition_4 y).rankMeasure = y.rankMeasure := L2Filtration.stepIdentityEq _ _ _ y
theorem stepConditionIdentity (y : M.F) : radius (C.stepCondition_4 y) = radius y := (L2Filtration.matrixIdentity_18 _ _ _ y y).2
theorem distBound_238 (y y' : M.F) : dist (C.stepCondition_4 y) (C.stepCondition_4 y') ≤ dist y y' := by
  simpa [stepCondition_4] using (L2Filtration.lipschitzWithInProof _ _ _).dist_le_mul y y'

def existsLogCard (c : Fin C.n → ℝ) : ℝ := ∑ j, c j * (rank (C.up Unit j) - rank (C.low Unit j))

private theorem matrixIdentity_555 (c : Fin C.n → ℝ) (y : M.F) : (C.mvPolynomialPolynomial_2 c y).firstMoment =
    ∑ j, (conePairing (L2Filtration.ofLatticeElement (C.up Unit j)) y - conePairing (L2Filtration.ofLatticeElement (C.low Unit j)) y) - C.existsLogCard c := by
  have hm : ArithmeticProofFramework.totalRank (C.grImpl.Sub Unit) = ∑ j, (rank (C.up Unit j) - rank (C.low Unit j)) := by
    rw [ArithmeticProofFramework.totalRank, ← C.framePreEqTop (S := fun _ => ⊤) fun _ => le_top, subCardEq, framePreLow_2]
    simp only [top_inf_eq]
  have int := fun (S : M.Sub Unit) j => L2Filtration.integrableGtStep S (y.shift (-c j))
  have e : ∀ a, val ((C.mvPolynomialPolynomial_2 c y).step a) - (if a ≤ 0 then ArithmeticProofFramework.totalRank (C.grImpl.Sub Unit) else 0) =
      ∑ j, ((val (C.up Unit j ⊓ (y.shift (-c j)).step a) - if a ≤ 0 then val (C.up Unit j) else 0) -
        (val (C.low Unit j ⊓ (y.shift (-c j)).step a) - if a ≤ 0 then val (C.low Unit j) else 0)) := fun a => by
    rw [stepEqFramePre, subCardEq, framePreLow_2, hm]
    simp only [subCardEq, L2Filtration.natAbsEqStep, sub_neg_eq_add, inf_comm (y.step _)]
    split_ifs
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [sub_zero]
  rw [L2Filtration.stepIdentity_16]
  simp only [e]
  rw [integral_finsetSum _ fun j _ => by exact (int _ j).sub (int _ j), existsLogCard, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sub (int _ j) (int _ j), ← L2Filtration.stepIdentity_3, ← L2Filtration.stepIdentity_3, L2Filtration.matrixIdentity_26,
    L2Filtration.matrixIdentity_26, L2Filtration.matrixIdentityEq, L2Filtration.matrixIdentityEq, subCardEq, subCardEq]
  ring

theorem subIdentity_54 (c : Fin C.n → ℝ) (y : M.F) : (C.mvPolynomialPolynomial_2 c y).firstMoment = y.firstMoment - C.existsLogCard c := by
  have h := C.matrixIdentity_555 0 y
  rw [lBound, stepConditionIdentity_5] at h
  rw [matrixIdentity_555, h]
  simp [existsLogCard]

theorem addIdentity_73 (c c' : Fin C.n → ℝ) {y z : M.F}
    (h : ∀ j a b, C.oneLeValuation j (y.step a) ⊓ C.oneLeValuation j (z.step b) ≤ C.oneLeValuation j (y.step a ⊓ z.step b)) :
    C.mvPolynomialPolynomial_2 c y ⊞₂ C.mvPolynomialPolynomial_2 c' z = C.mvPolynomialPolynomial_2 (c + c') (y ⊞₂ z) := by
  refine L2Filtration.zIdentity_6 (fun a b => ?_) (le_of_eq ?_)
  · rw [stepEqFramePre, stepEqFramePre, stepEqFramePre, framePreIdentity, ← C.framePreIdentity_7 fun j => (y ⊞₂ z).step _]
    refine C.framePreBound fun j => C.cellBound j ((h j _ _).trans (C.cellBound j ?_))
    rw [show a + b + (c + c') j = a + c j + (b + c' j) by rw [Pi.add_apply]; ring]
    exact L2Filtration.stepBoundInProof_3 y z _ _
  · simp only [subIdentity_54, L2Filtration.addIdentity, existsLogCard, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring

theorem addIdentity_248 (c c' : Fin C.n → ℝ) (y : M.F) : C.mvPolynomialPolynomial_2 c 0 ⊞₂ C.mvPolynomialPolynomial_2 c' y = C.mvPolynomialPolynomial_2 (c + c') y := by
  rw [C.addIdentity_73 c c', xIdentity]
  intro j a b
  rw [L2Filtration.stepEqBot]
  split_ifs
  · rw [top_inf_eq]; exact inf_le_right
  · rw [bot_inf_eq]; exact inf_le_left

theorem distBound_243 (c : Fin C.n → ℝ) (y y' : M.F) : dist (C.mvPolynomialPolynomial_2 c y) (C.mvPolynomialPolynomial_2 c y') ≤ dist y y' := by
  have e : ∀ y, C.mvPolynomialPolynomial_2 c y = C.mvPolynomialPolynomial_2 c 0 ⊞₂ C.stepCondition_4 y := fun y => by rw [← lBound, addIdentity_248, add_zero]
  rw [e y, e y']
  exact (distBound _ _ _ _).trans (by simpa using C.distBound_238 y y')

theorem valueEqZero_704 {c : Fin C.n → ℝ} {z : M.F} (h : ∀ j a, a ≤ c j → C.c j.castSucc ≤ z.step a)
    (h' : ∀ j a, c j < a → z.step a ≤ C.c j.succ) : C.mvPolynomialPolynomial_2 c z = 0 := by
  ext1
  funext a
  rw [stepEqFramePre, L2Filtration.stepEqBot]
  split_ifs with ha
  · exact C.framePreEqTop fun j => (nIdentity _).trans_le (h j _ (by linarith))
  · exact C.framePreEqBot fun j => (h' j _ (by linarith [not_le.1 ha])).trans_eq (nIdentity _).symm

end SubAntiAntitoneCastSuccLeSuccData

theorem stepBoundInProof_23 (V : M.F) {η : ℝ} (hη : 0 < η) : ∃ (C : M.SubAntiAntitoneCastSuccLeSuccData) (c : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ radius (C.mvPolynomialPolynomial_2 c V) ≤ η := by
  obtain ⟨n, hn⟩ := ((L2Filtration.tendstoGtDist_2 V).eventually_lt_const (half_pos hη)).exists
  have hm : 0 < √(ArithmeticProofFramework.totalRank (M.Sub Unit)) + 1 := by positivity
  set δ := η / 2 / (√(ArithmeticProofFramework.totalRank (M.Sub Unit)) + 1) with hLe_2
  have hδ : 0 < δ := by positivity
  set Z := (V.truncate n).discretize δ 0 hδ with hZImpl
  have isOpenMemTarget : dist V Z ≤ η := by
    have h₁ := dist_triangle V (V.truncate n) Z
    have h₂ := L2Filtration.distLeMul (θ := 0) hδ (V.truncate n)
    have h₃ : δ * √(ArithmeticProofFramework.totalRank (M.Sub Unit)) ≤ η / 2 := by
      rw [hLe_2, div_mul_eq_mul_div, div_le_iff₀ hm]
      exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hη).le
    linarith
  have step : ∀ a, Z.step a = (V.truncate n).step (δ * ⌈a / δ⌉) := fun a => by simp [hZImpl]
  have normLePow : ∀ k : ℤ, Z.step (δ * k) = (V.truncate n).step (δ * k) := fun k => by
    rw [step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  obtain ⟨r, hr⟩ := exists_nat_ge ((n : ℝ) / δ)
  rw [div_le_iff₀ hδ] at hr
  let C : M.SubAntiAntitoneCastSuccLeSuccData :=
    { n := 2 * r + 1
      c j := Z.step (δ * ((j : ℤ) - r : ℤ))
      anti i j h := Z.anti (by have : (i : ℕ) ≤ j := h; gcongr)
      first := by
        rw [normLePow]
        exact (L2Filtration.lowIteEqLeft V n).low _ (by simp; linarith)
      last := by
        rw [normLePow]
        exact (L2Filtration.lowIteEqLeft V n).high _ (by simp; linarith) }
  refine ⟨C, fun j => δ * ((j : ℤ) - r : ℤ), fun j => ?_, ?_⟩
  · change Z.step _ = ⊤ ∨ Z.step _ = ⊥ ∨ ∃ a, Z.step _ = V.step a
    rw [normLePow, L2Filtration.stepIdentity]
    split_ifs
    exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
  · rw [radius, ← C.valueEqZero_704 (z := Z) (fun j a ha => Z.anti ha) fun j a ha => ?_]
    · exact (C.distBound_243 _ _ _).trans isOpenMemTarget
    · change Z.step a ≤ Z.step (δ * (((j : ℕ) + 1 : ℕ) - r : ℤ))
      rw [normLePow, step]
      refine (V.truncate n).anti (mul_le_mul_of_nonneg_left (Int.cast_le.2 ?_) hδ.le)
      have : ((j : ℤ) - r : ℤ) < ⌈a / δ⌉ := Int.lt_ceil.2 (by rwa [lt_div_iff₀' hδ])
      push_cast
      omega

end FiniteMassSubmoduleSystem
end ArithmeticProofFramework
