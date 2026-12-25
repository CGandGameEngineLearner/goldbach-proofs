module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework

theorem iocIdentity_22 (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + (N + 1 : ℕ)), f i = ∑ i ∈ Finset.Ioc m (m + N), f i + f (m + N + 1) := by
  have : Finset.Ioc m (m + (N + 1 : ℕ)) = insert (m + N + 1) (Finset.Ioc m (m + N)) := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [this, Finset.sum_insert (by simp), add_comm]

theorem iocEqAdd (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + N), (f i - f (i + 1)) = f (m + 1) - f (m + N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [iocIdentity_22, ih]
    push_cast
    ring_nf

theorem iocSucc {g h : ℝ → ℝ} {φ ε δ : ℝ} (hδ : 0 < δ) (hφ : 0 ≤ φ)
    (int : ∀ a b, IntervalIntegrable g volume a b) (anti : Antitone h)
    (evalBoundInProof : ∀ a b, a ≤ b → |g a - g b| ≤ φ * (h a - h b) + ε) (m : ℤ) (N : ℕ) :
    |(∫ a in (m * δ)..((m + N) * δ), g a) - δ * ∑ i ∈ Finset.Ioc m (m + N), g (i * δ)| ≤
      δ * (φ * (h (m * δ) - h ((m + N) * δ)) + N * ε) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set a : ℝ := (m + N) * δ with ha
    have e : ((m : ℝ) + (N + 1 : ℕ)) * δ = a + δ := by push_cast; ring
    have e' : ((m + N + 1 : ℤ) : ℝ) * δ = a + δ := by push_cast; ring
    have last : |(∫ s in a..(a + δ), g s) - δ * g (a + δ)| ≤ δ * (φ * (h a - h (a + δ)) + ε) := by
      have : (∫ s in a..(a + δ), g s) - δ * g (a + δ) = ∫ s in a..(a + δ), (g s - g (a + δ)) := by
        rw [intervalIntegral.integral_sub (int _ _) intervalIntegrable_const, intervalIntegral.integral_const]
        simp
      rw [this]
      have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + δ)
        (f := fun s => g s - g (a + δ)) (C := φ * (h a - h (a + δ)) + ε) fun s hs => by
          rw [uIoc_of_le (by linarith)] at hs
          have := mul_le_mul_of_nonneg_left (anti hs.1.le) hφ
          exact (evalBoundInProof s _ hs.2).trans (by linarith)
      rwa [add_sub_cancel_left, abs_of_pos hδ, mul_comm] at bound
    rw [iocIdentity_22, e, e', ← intervalIntegral.integral_add_adjacent_intervals (int _ a) (int a _)]
    have := abs_add_le _ _ |>.trans (add_le_add ih last)
    convert this using 2
    · ring
    · push_cast; ring

namespace L2Filtration
open RadialMetricAction RealValuedLattice
variable {L : Type*} [CompleteRankLattice L]

theorem LowStepFtopData.mono {x : L2Filtration L} {R R' : ℝ} (h : LowStepFtopData x R) (le : R ≤ R') : LowStepFtopData x R' :=
  ⟨fun a ha => h.low a (by linarith), fun a ha => h.high a (by linarith)⟩

theorem LowStepFtopData.smul {x : L2Filtration L} {R : ℝ} (h : LowStepFtopData x R) (ξ : ℝ≥0) : LowStepFtopData (ξ • x) (ξ * R) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RadialMetricAction.valueEqZero_3, NNReal.coe_zero, zero_mul]
    exact ⟨fun a ha => constEqTop_2 (by simpa using ha), fun a ha => constEqBot_3 ha⟩
  · have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> rw [stepBoundInProof hξ]
    · exact h.low _ (by rw [div_le_iff₀ hpos]; linarith)
    · exact h.high _ (by rw [gt_iff_lt, lt_div_iff₀ hpos]; linarith)

theorem LowStepFtopData.lamIdentity_2 {x : L2Filtration L} {R : ℝ≥0} (h : LowStepFtopData x R) : x.truncate R = x := by
  ext a
  rw [stepIdentity]
  split_ifs with h₁ h₂
  exacts [(h.low a h₁).symm, rfl, (h.high a (not_le.1 h₂)).symm]

theorem LowStepFtopData.filterLeB {x : L2Filtration L} {R : ℝ} (h : LowStepFtopData x R) (hR : 0 ≤ R) (hm : totalRank L ≤ 1) : radius x ≤ R :=
  (sq_le_sq₀ (valueNonneg x) hR).1 <| (powBoundInProof_60 (h.low _ le_rfl) h.high).trans <|
    mul_le_of_le_one_right (sq_nonneg R) hm

theorem stepBoundInProof_7 (x : L2Filtration L) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : (x.discretize δ 0 hδ).step a ≤ x.step a := by
  refine x.anti ?_
  rw [zero_add, sub_zero, ← div_le_iff₀' hδ]
  exact Int.le_ceil _

theorem LowStepFtopData.inlBound {x : L2Filtration L} {R δ : ℝ} (h : LowStepFtopData x R) (hδ : 0 < δ) : LowStepFtopData (x.discretize δ 0 hδ) (R + δ) where
  low a ha := h.low _ <| by
    have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    rw [zero_add, sub_zero]
    linarith
  high a ha := le_bot_iff.1 ((stepBoundInProof_7 x hδ a).trans (h.high a (by linarith)).le)

theorem LowStepFtopData.rangeInlBound_2 {x : L2Filtration L} {R δ : ℝ} (h : LowStepFtopData x R) (hδ : 0 < δ) :
    (range (x.discretize δ 0 hδ).step).Finite := by
  have := rangeInlBound x 0 hδ (R + δ).toNNReal
  rwa [((h.inlBound hδ).mono (Real.le_coe_toNNReal _)).lamIdentity_2] at this

theorem LowStepFtopData.inlBoundEqIoc {x : L2Filtration L} {R δ : ℝ} (h : LowStepFtopData x R) (hδ : 0 < δ) (χ : L → ℝ) (h₀ : χ ⊥ = 0)
    (h₁ : χ ⊤ = 0) {K : ℕ} (hK : R + δ ≤ K * δ) :
    ∫ a, χ ((x.discretize δ 0 hδ).step a) = δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ)) := by
  have normLePow : ∀ i : ℤ, (x.discretize δ 0 hδ).step (δ * i) = x.step (δ * i) := fun i => by
    rw [inlBoundEqStep, zero_add, sub_zero, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  have hW := (h.inlBound hδ).mono hK
  rw [integralEqIoc hδ (r := K) (fun a => by rw [normLePow, inlBoundEqStep, zero_add, sub_zero])
    (fun a ha => by rw [hW.low a ha, h₁]) fun a ha => by rw [hW.high a ha, h₀]]
  simp only [mul_comm _ δ, normLePow]

theorem LowStepFtopData.stepIoc {x : L2Filtration L} {R φ ε δ : ℝ} (h : LowStepFtopData x R) (fin : (range x.step).Finite)
    (hδ : 0 < δ) (hφ : 0 ≤ φ) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0)
    (evalBoundInProof : ∀ a b, a ≤ b → |χ (x.step a) - χ (x.step b)| ≤ φ * (val (x.step a) - val (x.step b)) + ε)
    {K : ℕ} (hK : R ≤ K * δ) :
    |(∫ a, χ (x.step a)) - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ))| ≤
      δ * (φ * totalRank L + 2 * K * ε) := by
  have int := integrableGtStep_3 fin χ h₀ h₁
  have main := iocSucc hδ hφ (fun a b => int.intervalIntegrable)
    (fun a b hab => strictMonotoneLe (x.anti hab)) evalBoundInProof (-K) (2 * K)
  have e₁ : -(K : ℤ) + (2 * K : ℕ) = K := by push_cast; ring
  have e₂ : (((-K : ℤ) : ℝ) + (2 * K : ℕ)) * δ = K * δ := by push_cast; ring
  have e₃ : ((-K : ℤ) : ℝ) * δ = -(K * δ) := by push_cast; ring
  have hW := h.mono hK
  rw [e₁, e₂, e₃, intervalIntegral.integral_eq_integral_of_support_subset] at main
  · refine main.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ hφ) (by simp)) hδ.le)
    linarith [leTopOrdNonnegLe (x.step (-(K * δ))), padicValRatNonneg (x.step (K * δ))]
  · intro a ha
    by_contra hn
    refine ha (?_ : χ (x.step a) = 0)
    rcases not_and_or.1 hn with h' | h'
    · rw [hW.low a (not_lt.1 h'), h₁]
    · rw [hW.high a (not_le.1 h'), h₀]

theorem distIdentity_14 (hm : totalRank L = 1) (x : L2Filtration L) (c : ℝ) : dist (x.shift c) x = |c| := by
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq_eq_abs, integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, matrixIdentity_33,
    matrixIdentity_26, matrixIdentity_33, natAbsEqAdd, hm]
  congr 1
  ring

theorem subLeDist_2 (hm : totalRank L = 1) (x y : L2Filtration L) : |x.firstMoment - y.firstMoment| ≤ dist x y := by
  have h := matrixLeDist_2 (const 1) x y
  have e : radius (const 1 : L2Filtration L) = 1 := by
    rw [← Real.sqrt_sq (valueNonneg _), ← matrixEqPow, matrixEqMul, cardEqC, hm]
    simp
  rwa [matrixEqMul, matrixEqMul, e, one_mul, one_mul, one_mul] at h

theorem distBound_103 (hm : totalRank L = 1) (x y : L2Filtration L) : dist x.shiftByNegFirstMoment y.shiftByNegFirstMoment ≤ 2 * dist x y := by
  have h₁ := dist_triangle x.shiftByNegFirstMoment (y.shift (-x.firstMoment)) y.shiftByNegFirstMoment
  have h₂ : dist x.shiftByNegFirstMoment (y.shift (-x.firstMoment)) = dist x y := distIdentity_17 x y _
  have h₃ : dist (y.shift (-x.firstMoment)) y.shiftByNegFirstMoment = |y.firstMoment - x.firstMoment| := by
    rw [← distIdentity_14 hm y.shiftByNegFirstMoment, shiftByNegFirstMoment, natAbsIdentity]
    congr 2
    ring
  have h₄ := subLeDist_2 hm y x
  rw [dist_comm] at h₄
  linarith

end L2Filtration
end ArithmeticProofFramework
