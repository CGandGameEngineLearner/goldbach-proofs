import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallAndTraceless

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallAndTraceless

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5StressRecursion

/-! ## Section 1: Stress Operator Definitions, Integrability, Linearity, and Variable Swap -/

/-- Stress kernel `χ(‖a - b‖ / T) * ‖a - b‖ ^ (-s - 2) * ⟪A a (a - b), a - b⟫_ℝ`. -/
noncomputable def stressKernel {d : ℕ} (s T : ℝ) (A : Amb d → (Amb d →L[ℝ] Amb d))
    (a b : Amb d) : ℝ :=
  stressChi (‖a - b‖ / T) * ‖a - b‖ ^ (-s - 2) * ⟪A a (a - b), a - b⟫_ℝ

/-- Stress operator `S_T(A) = nuDouble d N x (stressKernel s T A)`. -/
noncomputable def stressOp (d N : ℕ) (x : Fin N → S d) (s T : ℝ)
    (A : Amb d → (Amb d →L[ℝ] Amb d)) : ℝ :=
  nuDouble d N x (stressKernel s T A)

/-- Global stress trace constant `c_* = S_R(I) / (d * N)`. -/
noncomputable def stressConst (d N : ℕ) (x : Fin N → S d) (s : ℝ) : ℝ :=
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  stressOp d N x s R (Part4bGeomOps.tanId R) / ((d : ℝ) * (N : ℝ))

/-- Centered stress operator `R_T(A) = S_T(A) - c_* * N * ∫ tr(A(R • z)) dσ(z)`. -/
noncomputable def stressRem (d N : ℕ) (x : Fin N → S d) (s T : ℝ)
    (A : Amb d → (Amb d →L[ℝ] Amb d)) : ℝ :=
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  stressOp d N x s T A -
    stressConst d N x s *
      ((N : ℝ) * ∫ z : S d, Part4bGeomOps.tensorTrace (A (R • (z : Amb d))) ∂(sigma d))

/-- `T`-scale smooth symmetric-tangent stress test `A` with amplitude `B` and smoothness `m`. -/
def IsStressTest (d : ℕ) (R : ℝ) (m : ℕ) (x₀ : Amb d) (T B : ℝ)
    (A : Amb d → (Amb d →L[ℝ] Amb d)) : Prop :=
  0 ≤ B ∧ ContDiff ℝ (m : ℕ) A ∧
  (∀ y : Amb d, T < ‖y - x₀‖ → A y = 0) ∧
  (∀ y : Amb d, ‖y‖ = R → Part4bGeomOps.IsSymmTan R y (A y)) ∧
  (∀ j ≤ m, ∀ y : Amb d, ‖iteratedFDeriv ℝ j A y‖ ≤ B * T ^ (-(j : ℝ)))

lemma stressKernel_self {d : ℕ} (s T : ℝ) (A : Amb d → (Amb d →L[ℝ] Amb d)) (a : Amb d) :
    stressKernel s T A a a = 0 := by
  simp [stressKernel]

lemma stressKernel_abs_le {d : ℕ} {s T M : ℝ} (hM : 0 ≤ M)
    {A : Amb d → (Amb d →L[ℝ] Amb d)} (hA : ∀ a : Amb d, ‖A a‖ ≤ M) (a b : Amb d) :
    |stressKernel s T A a b| ≤ M * ‖a - b‖ ^ (-s) := by
  by_cases hab : a = b
  · subst hab; rw [stressKernel_self, abs_zero]
    exact mul_nonneg hM (Real.rpow_nonneg (norm_nonneg _) _)
  · have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
    have hchi : |stressChi (‖a - b‖ / T)| ≤ 1 := by
      rw [abs_of_nonneg (stressChi_nonneg _)]; exact stressChi_le_one _
    have hinn : |⟪A a (a - b), a - b⟫_ℝ| ≤ M * ‖a - b‖ ^ 2 := by
      calc |⟪A a (a - b), a - b⟫_ℝ|
          ≤ ‖A a (a - b)‖ * ‖a - b‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖A a‖ * ‖a - b‖) * ‖a - b‖ := mul_le_mul_of_nonneg_right ((A a).le_opNorm _) (norm_nonneg _)
        _ ≤ (M * ‖a - b‖) * ‖a - b‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hA a) (norm_nonneg _)) (norm_nonneg _)
        _ = M * ‖a - b‖ ^ 2 := by ring
    have hpow : ‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ 2 = ‖a - b‖ ^ (-s) := by
      rw [← Real.rpow_natCast ‖a - b‖ 2, ← Real.rpow_add hpos]; congr 1; push_cast; ring
    dsimp only [stressKernel]
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc |stressChi (‖a - b‖ / T)| * ‖a - b‖ ^ (-s - 2) * |⟪A a (a - b), a - b⟫_ℝ|
        ≤ 1 * ‖a - b‖ ^ (-s - 2) * (M * ‖a - b‖ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hchi (Real.rpow_nonneg (norm_nonneg _) _)) hinn
            (abs_nonneg _) (mul_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg _) _))
      _ = M * (‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ 2) := by ring
      _ = M * ‖a - b‖ ^ (-s) := by rw [hpow]

lemma stressKernel_measurable {d : ℕ} (s T : ℝ) {A : Amb d → (Amb d →L[ℝ] Amb d)}
    (hA : Measurable A) : Measurable (Function.uncurry (stressKernel s T A)) := by
  have hdiff : Measurable (fun p : Amb d × Amb d => p.1 - p.2) :=
    (continuous_fst.sub continuous_snd).measurable
  have hnorm : Measurable (fun p : Amb d × Amb d => ‖p.1 - p.2‖) :=
    continuous_norm.measurable.comp hdiff
  have hchi : Measurable (fun p : Amb d × Amb d => stressChi (‖p.1 - p.2‖ / T)) :=
    stressChi_contDiff.continuous.measurable.comp (hnorm.div_const T)
  have hrp : Measurable (fun p : Amb d × Amb d => ‖p.1 - p.2‖ ^ (-s - 2)) :=
    hnorm.pow_const (-s - 2)
  have happ : Measurable (fun p : Amb d × Amb d => A p.1 (p.1 - p.2)) :=
    (isBoundedBilinearMap_apply.continuous.measurable).comp ((hA.comp measurable_fst).prodMk hdiff)
  have hinn : Measurable (fun p : Amb d × Amb d => ⟪A p.1 (p.1 - p.2), p.1 - p.2⟫_ℝ) :=
    continuous_inner.measurable.comp (happ.prodMk hdiff)
  exact (hchi.mul hrp).mul hinn

lemma stressOp_eq_ptsDoubleOn {d N : ℕ} (x : Fin N → S d) (s T : ℝ)
    (A : Amb d → (Amb d →L[ℝ] Amb d)) :
    stressOp d N x s T A = ptsDoubleOn d N N N x x Set.univ Set.univ (stressKernel s T A) := by
  unfold stressOp nuDouble ptsDoubleOn
  simp only [Set.mem_univ, and_true, Set.indicator_univ]
  have hsum : (∑ i : Fin N, ∑ j : Fin N,
      if i = j then 0 else stressKernel s T A ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (x i : Amb d))
        ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (x j : Amb d))) =
      ∑ i : Fin N, ∑ j : Fin N,
      if x i ≠ x j then stressKernel s T A ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (x i : Amb d))
        ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (x j : Amb d)) else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : i = j
    · subst h1; simp
    · by_cases h2 : x i = x j
      · simp [h1, h2, stressKernel_self]
      · simp [h1, h2]
  rw [hsum]

/-- Subtraction linearity for `ptsDoubleOn` of two integrable kernels. -/
lemma ptsDoubleOn_sub {d N n₁ n₂ : ℕ} {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
    {E₁ E₂ : Set (Amb d)} {K₁ K₂ : Amb d → Amb d → ℝ}
    (h1a : ∀ i : Fin n₁, Integrable (fun y : S d => E₂.indicator (K₁ ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₁ i : Amb d)))
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) (sigma d))
    (h2a : ∀ i : Fin n₁, Integrable (fun y : S d => E₂.indicator (K₂ ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₁ i : Amb d)))
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) (sigma d))
    (h1b : ∀ j : Fin n₂, Integrable (fun y : S d => E₁.indicator (fun x => K₁ x ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₂ j : Amb d)))
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) (sigma d))
    (h2b : ∀ j : Fin n₂, Integrable (fun y : S d => E₁.indicator (fun x => K₂ x ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₂ j : Amb d)))
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) (sigma d))
    (h1p : Integrable (fun p : S d × S d => E₁.indicator (fun x => E₂.indicator (K₁ x)
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.2 : Amb d))) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.1 : Amb d)))
      ((sigma d).prod (sigma d)))
    (h2p : Integrable (fun p : S d × S d => E₁.indicator (fun x => E₂.indicator (K₂ x)
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.2 : Amb d))) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.1 : Amb d)))
      ((sigma d).prod (sigma d))) :
    ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => K₁ a b - K₂ a b) =
      ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K₁ - ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K₂ := by
  have hneg : ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => (-1 : ℝ) * K₂ a b) =
      (-1 : ℝ) * ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K₂ :=
    ptsDoubleOn_smul (-1 : ℝ) K₂
  have h2a' : ∀ i : Fin n₁, Integrable (fun y : S d => E₂.indicator (fun b => (-1 : ℝ) * K₂ ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₁ i : Amb d)) b)
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) (sigma d) := fun i => by
    refine (h2a i).const_mul (-1 : ℝ) |>.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d) ∈ E₂
    · simp only [Set.indicator_of_mem hy]
    · simp only [Set.indicator_of_notMem hy, mul_zero]
  have h2b' : ∀ j : Fin n₂, Integrable (fun y : S d => E₁.indicator (fun x => (-1 : ℝ) * K₂ x ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₂ j : Amb d)))
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) (sigma d) := fun j => by
    refine (h2b j).const_mul (-1 : ℝ) |>.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hy : (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d) ∈ E₁
    · simp only [Set.indicator_of_mem hy]
    · simp only [Set.indicator_of_notMem hy, mul_zero]
  have h2p' : Integrable (fun p : S d × S d => E₁.indicator (fun x => E₂.indicator (fun b => (-1 : ℝ) * K₂ x b)
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.2 : Amb d))) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.1 : Amb d)))
      ((sigma d).prod (sigma d)) := by
    refine (h2p.const_mul (-1 : ℝ)).congr (Eventually.of_forall fun p => ?_)
    dsimp only
    by_cases h1 : (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.1 : Amb d) ∈ E₁
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1]
      by_cases h2 : (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.2 : Amb d) ∈ E₂
      · rw [Set.indicator_of_mem h2, Set.indicator_of_mem h2]
      · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h2, mul_zero]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1, mul_zero]
  have heq : (fun a b => K₁ a b - K₂ a b) = fun a b => K₁ a b + (-1 : ℝ) * K₂ a b := by
    ext a b; ring
  rw [heq, ptsDoubleOn_add h1a h2a' h1b h2b' h1p h2p', hneg]; ring

/-- Swapping variables `(a, b)` and sets `(E₁, E₂)` in `ptsDoubleOn` for any integrable kernel. -/
lemma ptsDoubleOn_swap_vars {d N n₁ n₂ : ℕ} {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
    {E₁ E₂ : Set (Amb d)} {K : Amb d → Amb d → ℝ}
    (hp : Integrable (fun p : S d × S d => E₁.indicator (fun a => E₂.indicator (K a)
      ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.2 : Amb d))) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.1 : Amb d)))
      ((sigma d).prod (sigma d))) :
    ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K =
      ptsDoubleOn d N n₂ n₁ pts₂ pts₁ E₂ E₁ (fun a b => K b a) := by
  unfold ptsDoubleOn; dsimp only
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have h1 : (∑ i : Fin n₁, ∑ j : Fin n₂,
      if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
      then K (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0) =
      ∑ j : Fin n₂, ∑ i : Fin n₁,
      if pts₂ j ≠ pts₁ i ∧ R • (pts₂ j : Amb d) ∈ E₂ ∧ R • (pts₁ i : Amb d) ∈ E₁
      then K (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hiff : (pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂) ↔
        (pts₂ j ≠ pts₁ i ∧ R • (pts₂ j : Amb d) ∈ E₂ ∧ R • (pts₁ i : Amb d) ∈ E₁) :=
      ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
    have hpeq : (pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂) =
        (pts₂ j ≠ pts₁ i ∧ R • (pts₂ j : Amb d) ∈ E₂ ∧ R • (pts₁ i : Amb d) ∈ E₁) := propext hiff
    simp_rw [hpeq]
  have h4 : (∫ y₁ : S d, ∫ y₂ : S d, E₁.indicator (fun a => E₂.indicator (K a) (R • (y₂ : Amb d)))
        (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)) =
      ∫ y₁ : S d, ∫ y₂ : S d, E₂.indicator (fun a => E₁.indicator (fun b => K b a) (R • (y₂ : Amb d)))
        (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d) := by
    rw [MeasureTheory.integral_integral_swap hp]
    refine integral_congr_ae (Eventually.of_forall fun y₂ => integral_congr_ae (Eventually.of_forall fun y₁ => ?_))
    dsimp only
    by_cases h1p : R • (y₁ : Amb d) ∈ E₁ <;> by_cases h2p : R • (y₂ : Amb d) ∈ E₂
    · rw [Set.indicator_of_mem h1p, Set.indicator_of_mem h2p, Set.indicator_of_mem h2p, Set.indicator_of_mem h1p]
    · rw [Set.indicator_of_mem h1p, Set.indicator_of_notMem h2p, Set.indicator_of_notMem h2p]
    · rw [Set.indicator_of_notMem h1p, Set.indicator_of_mem h2p, Set.indicator_of_notMem h1p]
    · rw [Set.indicator_of_notMem h1p, Set.indicator_of_notMem h2p]
  rw [h1, h4]; ring

lemma stressOp_congr_on_sphere {d N : ℕ} {x : Fin N → S d} {s T : ℝ}
    {A₁ A₂ : Amb d → (Amb d →L[ℝ] Amb d)}
    (h : ∀ y : S d, A₁ ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d)) =
      A₂ ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) :
    stressOp d N x s T A₁ = stressOp d N x s T A₂ := by
  unfold stressOp nuDouble; dsimp only [stressKernel]
  have h1 : ∀ y₁ y₂ : S d,
      stressChi (‖(N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₁ : Amb d) - (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₂ : Amb d)‖ / T) *
        ‖(N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₁ : Amb d) - (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₂ : Amb d)‖ ^ (-s - 2) *
        ⟪A₁ ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₁ : Amb d)) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₁ : Amb d) - (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₂ : Amb d)),
          (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₁ : Amb d) - (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₂ : Amb d)⟫_ℝ =
      stressChi (‖(N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₁ : Amb d) - (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₂ : Amb d)‖ / T) *
        ‖(N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₁ : Amb d) - (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₂ : Amb d)‖ ^ (-s - 2) *
        ⟪A₂ ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₁ : Amb d)) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₁ : Amb d) - (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₂ : Amb d)),
          (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₁ : Amb d) - (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y₂ : Amb d)⟫_ℝ :=
    fun y₁ y₂ => by rw [h y₁]
  simp_rw [h1]

lemma stressOp_zero {d N : ℕ} (x : Fin N → S d) (s T : ℝ) :
    stressOp d N x s T (fun _ => 0) = 0 := by
  simp [stressOp, nuDouble, stressKernel]

lemma stressOp_smul {d N : ℕ} (x : Fin N → S d) (s T c : ℝ)
    (A : Amb d → (Amb d →L[ℝ] Amb d)) :
    stressOp d N x s T (fun y => c • A y) = c * stressOp d N x s T A := by
  rw [stressOp_eq_ptsDoubleOn, stressOp_eq_ptsDoubleOn, ← ptsDoubleOn_smul c (stressKernel s T A)]
  have heq : stressKernel s T (fun y => c • A y) = fun a b => c * stressKernel s T A a b := by
    ext a b; dsimp only [stressKernel]; rw [smul_apply, real_inner_smul_left]; ring
  rw [heq]

lemma stressOp_add {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) {x : Fin N → S d} {s T : ℝ} (hsd : s < (d : ℝ))
    {A₁ A₂ : Amb d → (Amb d →L[ℝ] Amb d)} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hm₁ : Measurable A₁) (hm₂ : Measurable A₂)
    (hb₁ : ∀ y : Amb d, ‖A₁ y‖ ≤ M₁) (hb₂ : ∀ y : Amb d, ‖A₂ y‖ ≤ M₂) :
    stressOp d N x s T (fun y => A₁ y + A₂ y) =
      stressOp d N x s T A₁ + stressOp d N x s T A₂ := by
  rw [stressOp_eq_ptsDoubleOn, stressOp_eq_ptsDoubleOn, stressOp_eq_ptsDoubleOn]
  have hi₁ := integrable_riesz_prod_sigma (N := N) hd hN hsd MeasurableSet.univ MeasurableSet.univ
    (stressKernel_measurable s T hm₁) hM₁ (stressKernel_abs_le hM₁ hb₁)
  have hi₂ := integrable_riesz_prod_sigma (N := N) hd hN hsd MeasurableSet.univ MeasurableSet.univ
    (stressKernel_measurable s T hm₂) hM₂ (stressKernel_abs_le hM₂ hb₂)
  dsimp only at hi₁ hi₂
  have hsum : (stressKernel s T fun y => A₁ y + A₂ y) = fun a b => stressKernel s T A₁ a b + stressKernel s T A₂ a b := by
    ext a b; dsimp only [stressKernel]; rw [add_apply, inner_add_left]; ring
  rw [hsum]
  exact ptsDoubleOn_add (fun i => hi₁.1 (x i)) (fun i => hi₂.1 (x i))
    (fun j => hi₁.2.1 (x j)) (fun j => hi₂.2.1 (x j)) hi₁.2.2 hi₂.2.2

lemma stressOp_sub {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) {x : Fin N → S d} {s T : ℝ} (hsd : s < (d : ℝ))
    {A₁ A₂ : Amb d → (Amb d →L[ℝ] Amb d)} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hm₁ : Measurable A₁) (hm₂ : Measurable A₂)
    (hb₁ : ∀ y : Amb d, ‖A₁ y‖ ≤ M₁) (hb₂ : ∀ y : Amb d, ‖A₂ y‖ ≤ M₂) :
    stressOp d N x s T (fun y => A₁ y - A₂ y) =
      stressOp d N x s T A₁ - stressOp d N x s T A₂ := by
  have heq : (fun y => A₁ y - A₂ y) = fun y => A₁ y + (-1 : ℝ) • A₂ y := by
    ext y u; simp [sub_eq_add_neg]
  have hm₂' : Measurable (fun y => (-1 : ℝ) • A₂ y) := hm₂.const_smul (-1 : ℝ)
  rw [heq, stressOp_add hd hN hsd hM₁ hM₂ hm₁ hm₂' hb₁
    (fun y => by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul]; exact hb₂ y),
    stressOp_smul]
  ring

lemma stressOp_finset_sum {ι : Type*} {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {x : Fin N → S d} {s T : ℝ} (hsd : s < (d : ℝ)) (S_fin : Finset ι)
    (A : ι → Amb d → (Amb d →L[ℝ] Amb d))
    (hA : ∀ i ∈ S_fin, Measurable (A i) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Amb d, ‖A i y‖ ≤ M) :
    stressOp d N x s T (fun y => ∑ i ∈ S_fin, A i y) =
      ∑ i ∈ S_fin, stressOp d N x s T (A i) := by
  induction S_fin using Finset.induction_on with
  | empty => simp [stressOp_zero]
  | insert a S_f ha ih =>
    have hAa := hA a (Finset.mem_insert_self a S_f)
    obtain ⟨Ma, hMa, hba⟩ := hAa.2
    have hrest : ∀ i ∈ S_f, Measurable (A i) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Amb d, ‖A i y‖ ≤ M :=
      fun i hi => hA i (Finset.mem_insert_of_mem hi)
    let Mf : ι → ℝ := fun i => if hi : i ∈ S_f then Classical.choose (hrest i hi).2 else 0
    have hMf : ∀ i ∈ S_f, 0 ≤ Mf i := fun i hi => by
      dsimp only [Mf]; simp only [hi, dite_true]; exact (Classical.choose_spec (hrest i hi).2).1
    have hbf : ∀ i ∈ S_f, ∀ y : Amb d, ‖A i y‖ ≤ Mf i := fun i hi y => by
      dsimp only [Mf]; simp only [hi, dite_true]; exact (Classical.choose_spec (hrest i hi).2).2 y
    have hm_sum : Measurable (fun y : Amb d => ∑ i ∈ S_f, A i y) :=
      Finset.measurable_sum S_f fun i hi => (hrest i hi).1
    have hb_sum : ∀ y : Amb d, ‖∑ i ∈ S_f, A i y‖ ≤ ∑ i ∈ S_f, Mf i := fun y =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hbf i hi y)
    have hM_nn : 0 ≤ ∑ i ∈ S_f, Mf i := Finset.sum_nonneg fun i hi => hMf i hi
    have hsplit : (fun y : Amb d => ∑ i ∈ insert a S_f, A i y) = fun y : Amb d => A a y + ∑ i ∈ S_f, A i y :=
      funext fun y => Finset.sum_insert ha
    rw [hsplit, stressOp_add hd hN hsd hMa hM_nn hAa.1 hm_sum hba hb_sum,
      Finset.sum_insert ha, ih hrest]

lemma stressRem_congr_on_sphere {d N : ℕ} {x : Fin N → S d} {s T : ℝ}
    {A₁ A₂ : Amb d → (Amb d →L[ℝ] Amb d)}
    (h : ∀ y : S d, A₁ ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d)) =
      A₂ ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) :
    stressRem d N x s T A₁ = stressRem d N x s T A₂ := by
  unfold stressRem; dsimp only
  rw [stressOp_congr_on_sphere h]
  congr 3
  exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [h z])

lemma stressRem_zero {d N : ℕ} (x : Fin N → S d) (s T : ℝ) :
    stressRem d N x s T (fun _ => 0) = 0 := by
  simp [stressRem, stressOp_zero, Part4bGeomOps.tensorTrace_zero]

lemma stressRem_smul {d N : ℕ} (x : Fin N → S d) (s T c : ℝ)
    (A : Amb d → (Amb d →L[ℝ] Amb d)) :
    stressRem d N x s T (fun y => c • A y) = c * stressRem d N x s T A := by
  unfold stressRem; dsimp only
  rw [stressOp_smul]
  have htr : (fun z : S d => Part4bGeomOps.tensorTrace (c • A ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (z : Amb d)))) =
      fun z : S d => c * Part4bGeomOps.tensorTrace (A ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (z : Amb d))) := by
    ext z; exact Part4bGeomOps.tensorTrace_smul _ _
  rw [htr, integral_const_mul]; ring

lemma stressRem_add {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) {x : Fin N → S d} {s T : ℝ} (hsd : s < (d : ℝ))
    {A₁ A₂ : Amb d → (Amb d →L[ℝ] Amb d)} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hm₁ : Measurable A₁) (hm₂ : Measurable A₂)
    (hb₁ : ∀ y : Amb d, ‖A₁ y‖ ≤ M₁) (hb₂ : ∀ y : Amb d, ‖A₂ y‖ ≤ M₂) :
    stressRem d N x s T (fun y => A₁ y + A₂ y) =
      stressRem d N x s T A₁ + stressRem d N x s T A₂ := by
  unfold stressRem; dsimp only
  rw [stressOp_add hd hN hsd hM₁ hM₂ hm₁ hm₂ hb₁ hb₂]
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have htr_cont : Continuous (Part4bGeomOps.tensorTrace (d := d)) := by
    let f_tr : (Amb d →L[ℝ] Amb d) →ₗ[ℝ] ℝ :=
      { toFun := Part4bGeomOps.tensorTrace
        map_add' := Part4bGeomOps.tensorTrace_add
        map_smul' := fun c L => by simpa using Part4bGeomOps.tensorTrace_smul c L }
    exact (f_tr.mkContinuous ((d + 1 : ℕ) : ℝ) fun L => by
      rw [Real.norm_eq_abs]; exact Part4bGeomOps.tensorTrace_le_norm L).continuous
  have hint : ∀ {A : Amb d → (Amb d →L[ℝ] Amb d)} {M : ℝ}, Measurable A → (∀ y, ‖A y‖ ≤ M) →
      Integrable (fun z : S d => Part4bGeomOps.tensorTrace (A (R • (z : Amb d)))) (sigma d) := by
    intro A M hm hb
    have hmeas : Measurable (fun z : S d => Part4bGeomOps.tensorTrace (A (R • (z : Amb d)))) :=
      htr_cont.measurable.comp (hm.comp (continuous_subtype_val.const_smul R).measurable)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (((d + 1 : ℕ) : ℝ) * max M 0)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact (Part4bGeomOps.tensorTrace_le_norm _).trans
      (mul_le_mul_of_nonneg_left ((hb _).trans (le_max_left _ _)) (Nat.cast_nonneg _))
  have htr : (fun z : S d => Part4bGeomOps.tensorTrace (A₁ (R • (z : Amb d)) + A₂ (R • (z : Amb d)))) =
      fun z : S d => Part4bGeomOps.tensorTrace (A₁ (R • (z : Amb d))) + Part4bGeomOps.tensorTrace (A₂ (R • (z : Amb d))) := by
    ext z; exact Part4bGeomOps.tensorTrace_add _ _
  rw [htr, integral_add (hint hm₁ hb₁) (hint hm₂ hb₂)]; ring

lemma stressRem_sub {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) {x : Fin N → S d} {s T : ℝ} (hsd : s < (d : ℝ))
    {A₁ A₂ : Amb d → (Amb d →L[ℝ] Amb d)} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hm₁ : Measurable A₁) (hm₂ : Measurable A₂)
    (hb₁ : ∀ y : Amb d, ‖A₁ y‖ ≤ M₁) (hb₂ : ∀ y : Amb d, ‖A₂ y‖ ≤ M₂) :
    stressRem d N x s T (fun y => A₁ y - A₂ y) =
      stressRem d N x s T A₁ - stressRem d N x s T A₂ := by
  have heq : (fun y => A₁ y - A₂ y) = fun y => A₁ y + (-1 : ℝ) • A₂ y := by
    ext y u; simp [sub_eq_add_neg]
  have hm₂' : Measurable (fun y => (-1 : ℝ) • A₂ y) := hm₂.const_smul (-1 : ℝ)
  rw [heq, stressRem_add hd hN hsd hM₁ hM₂ hm₁ hm₂' hb₁
    (fun y => by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul]; exact hb₂ y),
    stressRem_smul]
  ring

lemma stressRem_finset_sum {ι : Type*} {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {x : Fin N → S d} {s T : ℝ} (hsd : s < (d : ℝ)) (S_fin : Finset ι)
    (A : ι → Amb d → (Amb d →L[ℝ] Amb d))
    (hA : ∀ i ∈ S_fin, Measurable (A i) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Amb d, ‖A i y‖ ≤ M) :
    stressRem d N x s T (fun y => ∑ i ∈ S_fin, A i y) =
      ∑ i ∈ S_fin, stressRem d N x s T (A i) := by
  induction S_fin using Finset.induction_on with
  | empty => simp [stressRem_zero]
  | insert a S_f ha ih =>
    have hAa := hA a (Finset.mem_insert_self a S_f)
    obtain ⟨Ma, hMa, hba⟩ := hAa.2
    have hrest : ∀ i ∈ S_f, Measurable (A i) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Amb d, ‖A i y‖ ≤ M :=
      fun i hi => hA i (Finset.mem_insert_of_mem hi)
    let Mf : ι → ℝ := fun i => if hi : i ∈ S_f then Classical.choose (hrest i hi).2 else 0
    have hMf : ∀ i ∈ S_f, 0 ≤ Mf i := fun i hi => by
      dsimp only [Mf]; simp only [hi, dite_true]; exact (Classical.choose_spec (hrest i hi).2).1
    have hbf : ∀ i ∈ S_f, ∀ y : Amb d, ‖A i y‖ ≤ Mf i := fun i hi y => by
      dsimp only [Mf]; simp only [hi, dite_true]; exact (Classical.choose_spec (hrest i hi).2).2 y
    have hm_sum : Measurable (fun y : Amb d => ∑ i ∈ S_f, A i y) :=
      Finset.measurable_sum S_f fun i hi => (hrest i hi).1
    have hb_sum : ∀ y : Amb d, ‖∑ i ∈ S_f, A i y‖ ≤ ∑ i ∈ S_f, Mf i := fun y =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hbf i hi y)
    have hM_nn : 0 ≤ ∑ i ∈ S_f, Mf i := Finset.sum_nonneg fun i hi => hMf i hi
    have hsplit : (fun y : Amb d => ∑ i ∈ insert a S_f, A i y) = fun y : Amb d => A a y + ∑ i ∈ S_f, A i y :=
      funext fun y => Finset.sum_insert ha
    rw [hsplit, stressRem_add hd hN hsd hMa hM_nn hAa.1 hm_sum hba hb_sum,
      Finset.sum_insert ha, ih hrest]

lemma stressRem_tanId_R_eq_zero {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (x : Fin N → S d) (s : ℝ) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    stressRem d N x s R (Part4bGeomOps.tanId R) = 0 := by
  intro R
  have hR : 0 < R := scaleR_pos hN
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold stressRem stressConst; dsimp only
  have htr : (fun z : S d => Part4bGeomOps.tensorTrace (Part4bGeomOps.tanId R (R • (z : Amb d)))) =
      fun _ => (d : ℝ) := funext fun z => by
    have hzn : ‖R • (z : Amb d)‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, mem_sphere_zero_iff_norm.mp z.2, mul_one]
    exact Part4bGeomOps.tensorTrace_tanId hzn hR
  rw [htr, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  field_simp [hd_ne, hN_ne]; ring

/-! ## Section 2: Support-Localized Bivariate Shell Bound, Cutoff Difference, and `c_*` Bound -/

/-- Support-localized version of `ptsDoubleOn_biv_shell_bound`: if `H(R • y, b) = 0` for `‖R • y - x₀‖ > T_supp`,
the POU net covers only `{y : S d | ‖R • y - x₀‖ ≤ T_supp}` with cardinality `≤ C * (max 1 (T_supp / r)) ^ d`. -/
lemma ptsDoubleOn_biv_shell_supp_bound {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∃ C_sh : ℝ, 1 ≤ C_sh ∧
      ∀ {N n₁ n₂ : ℕ} (_ : 2 ≤ N) {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
        {p C₁ C₂ : ℝ} (_ : 0 ≤ p) {E₁ E₂ : Set (Amb d)}
        (_ : HasClippedCount d N n₁ pts₁ p m C₁ E₁)
        (_ : HasClippedCount d N n₂ pts₂ p m C₂ E₂)
        {x₀ : Amb d} (_ : ‖x₀‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {T_supp r M_H : ℝ} (_ : 0 ≤ T_supp)
        (_ : 1 ≤ r) (_ : 8 * r ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (_ : 0 ≤ M_H)
        {H : Amb d → Amb d → ℝ}
        (_ : ContDiff ℝ ((2 * m : ℕ) : ℕ) (Function.uncurry H))
        (_ : ∀ a : Amb d, H a a = 0)
        (_ : ∀ a b : Amb d, 2 * r < ‖a - b‖ → H a b = 0)
        (_ : ∀ y : S d, ∀ b : Amb d, T_supp < ‖(N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d) - x₀‖ →
          H ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d)) b = 0)
        (_ : ∀ k ≤ 2 * m, ∀ q : Amb d × Amb d, ‖iteratedFDeriv ℝ k (Function.uncurry H) q‖ ≤ M_H * r ^ (-(k : ℝ))),
        |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ H| ≤
          C_sh * C₁ * C₂ * M_H * (max 1 (T_supp / r)) ^ d * r ^ (2 * ((d : ℝ) - p)) := by
  obtain ⟨C_pou, hC_pou, hpou⟩ := exists_sphere_pou hd m
  obtain ⟨C_rad, hC_rad, hrad⟩ := radial_cutoff_iteratedFDeriv_bound (E := Amb d) m
  obtain ⟨C_pk, hC_pk, hpk⟩ := packing_card_le_ball hd
  set C_pair : ℝ := (2 ^ m : ℝ) ^ 2 * (C_pou * (8 ^ m : ℝ)) * (C_rad * (2 ^ m : ℝ)) *
    ((8 : ℝ) ^ (2 * m)) * (8 : ℝ) ^ (2 * (d : ℝ))
  set C_sh : ℝ := max 1 (C_pk * (2 : ℝ) ^ d * C_pair)
  refine ⟨C_sh, le_max_left _ _, fun {N n₁ n₂} hN {pts₁ pts₂ p C₁ C₂} hp0 {E₁ E₂} hE₁ hE₂
      {x₀} hx₀ {T_supp r M_H} hT_nn hr1 h8r3R hM_H {H} hH_cd hH0 hH_supp hH_supp_a hH_bd => ?_⟩
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hR_pos : 0 < R := scaleR_pos hN
  have hr_pos : 0 < r := by linarith
  have hrR_le2 : r / R ≤ 2 := by rw [div_le_iff₀ hR_pos]; linarith
  set E_supp : Set (S d) := {y : S d | ‖R • (y : Amb d) - x₀‖ ≤ T_supp}
  obtain ⟨A_net, ζ, hA_mem, hA_sep, hζ_cd, hζ_supp, _, hζ_sum, hζ_bd⟩ :=
    hpou E_supp R (r / R) hR_pos (div_pos hr_pos hR_pos) hrR_le2
  have hrR_mul : (r / R) * R = r := div_mul_cancel₀ r hR_pos.ne'
  let η : S d → Amb d → ℝ := fun u b => stressChi (‖b - R • (u : Amb d)‖ / (4 * r))
  have hdecomp : ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ H =
      ∑ u ∈ A_net, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => ζ u a * η u b * H a b) := by
    rw [← ptsDoubleOn_finset_sum_cont hE₁.1 hE₂.1 A_net (fun u a b => ζ u a * η u b * H a b)
      (fun u _ => (((hζ_cd u).continuous.comp continuous_fst).mul
        (((radial_cutoff_contDiff (R • (u : Amb d)) (4 * r)).continuous).comp continuous_snd)).mul hH_cd.continuous)]
    refine ptsDoubleOn_congr (fun y₁ y₂ _ _ _ => ?_) hd
    by_cases hy₁ : y₁ ∈ E_supp
    · by_cases hdist : 2 * r < ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖
      · rw [hH_supp _ _ hdist]
        symm; exact Finset.sum_eq_zero fun u _ => by simp
      · push Not at hdist
        have hterm : ∀ u ∈ A_net, ζ u (R • (y₁ : Amb d)) * η u (R • (y₂ : Amb d)) * H (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) =
            ζ u (R • (y₁ : Amb d)) * H (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) := fun u _ => by
          by_cases hu : 2 * r < ‖R • (y₁ : Amb d) - R • (u : Amb d)‖
          · rw [hζ_supp u _ (by rwa [hrR_mul]), zero_mul, zero_mul]
          · push Not at hu
            have htri : ‖R • (y₂ : Amb d) - R • (u : Amb d)‖ ≤ 4 * r := by
              have h1 := norm_add_le (R • (y₂ : Amb d) - R • (y₁ : Amb d)) (R • (y₁ : Amb d) - R • (u : Amb d))
              rw [sub_add_sub_cancel, norm_sub_rev (R • (y₂ : Amb d)) (R • (y₁ : Amb d))] at h1; linarith
            have hη1 : η u (R • (y₂ : Amb d)) = 1 :=
              stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr htri)
            rw [hη1, mul_one]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hζ_sum y₁ hy₁, one_mul]
    · have hgt : T_supp < ‖R • (y₁ : Amb d) - x₀‖ := lt_of_not_ge hy₁
      rw [hH_supp_a y₁ _ hgt]
      symm; exact Finset.sum_eq_zero fun u _ => by simp
  have h8r_pos : 0 < 8 * r := by positivity
  have hterm_bd : ∀ u ∈ A_net,
      |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => ζ u a * η u b * H a b)| ≤
        C_pair * C₁ * C₂ * M_H * r ^ (2 * ((d : ℝ) - p)) := fun u hu => by
    have hu_norm : ‖R • (u : Amb d)‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp u.2, mul_one]
    have hζ_b : ∀ i ≤ m, ∀ a : Amb d, ‖iteratedFDeriv ℝ i (ζ u) a‖ ≤ (C_pou * (8 ^ m : ℝ)) * (8 * r) ^ (-(i : ℝ)) := fun i hi a => by
      refine (hζ_bd u hu i hi a).trans ?_
      rw [hrR_mul]
      have hpow : r ^ (-(i : ℝ)) = (8 : ℝ) ^ i * (8 * r) ^ (-(i : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hr_pos.le, ← Real.rpow_natCast (8 : ℝ) i, ← mul_assoc,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 8), add_neg_cancel, Real.rpow_zero, one_mul]
      rw [hpow]
      have h8le : (8 : ℝ) ^ i ≤ (8 ^ m : ℝ) := by exact_mod_cast pow_le_pow_right₀ (by norm_num : 1 ≤ 8) hi
      calc C_pou * ((8 : ℝ) ^ i * (8 * r) ^ (-(i : ℝ)))
          = (C_pou * (8 : ℝ) ^ i) * (8 * r) ^ (-(i : ℝ)) := by ring
        _ ≤ (C_pou * (8 ^ m : ℝ)) * (8 * r) ^ (-(i : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8le (by linarith)) (by positivity)
    have hη_b : ∀ j ≤ m, ∀ b : Amb d, ‖iteratedFDeriv ℝ j (η u) b‖ ≤ (C_rad * (2 ^ m : ℝ)) * (8 * r) ^ (-(j : ℝ)) := fun j hj b => by
      refine (hrad (R • (u : Amb d)) (4 * r) (by positivity) j hj b).trans ?_
      have hpow : (4 * r) ^ (-(j : ℝ)) = (2 : ℝ) ^ j * (8 * r) ^ (-(j : ℝ)) := by
        rw [show (8 * r : ℝ) = 2 * (4 * r) by ring]
        conv_rhs => rw [Real.mul_rpow (by norm_num) (by positivity)]
        rw [← Real.rpow_natCast (2 : ℝ) j, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          (add_neg_cancel _), Real.rpow_zero, one_mul]
      rw [hpow]
      have h2le : (2 : ℝ) ^ j ≤ (2 ^ m : ℝ) := by exact_mod_cast pow_le_pow_right₀ (by norm_num : 1 ≤ 2) hj
      calc C_rad * ((2 : ℝ) ^ j * (8 * r) ^ (-(j : ℝ)))
          = (C_rad * (2 : ℝ) ^ j) * (8 * r) ^ (-(j : ℝ)) := by ring
        _ ≤ (C_rad * (2 ^ m : ℝ)) * (8 * r) ^ (-(j : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2le (by linarith)) (by positivity)
    have hH_b : ∀ k ≤ 2 * m, ∀ q : Amb d × Amb d,
        ‖iteratedFDeriv ℝ k (Function.uncurry H) q‖ ≤ (M_H * (8 : ℝ) ^ (2 * m)) * (8 * r) ^ (-(k : ℝ)) := fun k hk q => by
      refine (hH_bd k hk q).trans ?_
      have hpow : r ^ (-(k : ℝ)) = (8 : ℝ) ^ k * (8 * r) ^ (-(k : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hr_pos.le, ← Real.rpow_natCast (8 : ℝ) k, ← mul_assoc,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 8), add_neg_cancel, Real.rpow_zero, one_mul]
      rw [hpow]
      have h8le : (8 : ℝ) ^ k ≤ (8 : ℝ) ^ (2 * m) := pow_le_pow_right₀ (by norm_num) hk
      calc M_H * ((8 : ℝ) ^ k * (8 * r) ^ (-(k : ℝ)))
          = (M_H * (8 : ℝ) ^ k) * (8 * r) ^ (-(k : ℝ)) := by ring
        _ ≤ (M_H * (8 : ℝ) ^ (2 * m)) * (8 * r) ^ (-(k : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8le hM_H) (by positivity)
    have hpb := ptsDoubleOn_biv_pair_bound hE₁ hE₂ hu_norm hu_norm (by linarith) h8r3R
      (by positivity) (by positivity) (by positivity)
      ((hζ_cd u).of_le (by simp)) ((radial_cutoff_contDiff _ _).of_le (by simp))
      (fun a ha => hζ_supp u a (by rw [hrR_mul]; linarith))
      (fun b hb => stressChi_zero_of_two_le (by rw [le_div_iff₀ (by positivity)]; linarith))
      hζ_b hη_b hH_cd hH0 hH_b
    refine hpb.trans ?_
    rw [Real.mul_rpow (by norm_num) hr_pos.le]
    have h8exp : (8 : ℝ) ^ (2 * ((d : ℝ) - p)) ≤ (8 : ℝ) ^ (2 * (d : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hC1 : 0 ≤ C₁ := hE₁.2.1
    have hC2 : 0 ≤ C₂ := hE₂.2.1
    calc (2 ^ m : ℝ) ^ 2 * C₁ * C₂ * (C_pou * (8 ^ m : ℝ)) * (C_rad * (2 ^ m : ℝ)) *
            (M_H * (8 : ℝ) ^ (2 * m)) * ((8 : ℝ) ^ (2 * ((d : ℝ) - p)) * r ^ (2 * ((d : ℝ) - p)))
        ≤ (2 ^ m : ℝ) ^ 2 * C₁ * C₂ * (C_pou * (8 ^ m : ℝ)) * (C_rad * (2 ^ m : ℝ)) *
            (M_H * (8 : ℝ) ^ (2 * m)) * ((8 : ℝ) ^ (2 * (d : ℝ)) * r ^ (2 * ((d : ℝ) - p))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8exp (by positivity)) (by positivity)
      _ = C_pair * C₁ * C₂ * M_H * r ^ (2 * ((d : ℝ) - p)) := by dsimp only [C_pair]; ring
  have hcard : (A_net.card : ℝ) ≤ C_pk * (2 : ℝ) ^ d * (max 1 (T_supp / r)) ^ d := by
    let x0S : S d := ⟨R⁻¹ • x₀, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), hx₀, inv_mul_cancel₀ hR_pos.ne'])⟩
    set rad : ℝ := min 2 (max (r / R) (T_supp / R))
    have hrad_pos : 0 < rad := lt_min (by norm_num) (lt_of_lt_of_le (div_pos hr_pos hR_pos) (le_max_left _ _))
    have hrad_le2 : rad ≤ 2 := min_le_left _ _
    have hrR_le_rad : r / R ≤ rad := le_min hrR_le2 (le_max_left _ _)
    have hmem_ball : ∀ u ∈ A_net, ‖(u : Amb d) - (x0S : Amb d)‖ ≤ rad := fun u hu => by
      have h2 : ‖(u : Amb d) - (x0S : Amb d)‖ ≤ 2 := by
        have := norm_sub_le (u : Amb d) (x0S : Amb d)
        rw [mem_sphere_zero_iff_norm.mp u.2, mem_sphere_zero_iff_norm.mp x0S.2] at this; linarith
      have hT : ‖(u : Amb d) - (x0S : Amb d)‖ ≤ T_supp / R := by
        have h1 : ‖R • (u : Amb d) - x₀‖ ≤ T_supp := hA_mem u hu
        have heq : (u : Amb d) - (x0S : Amb d) = R⁻¹ • (R • (u : Amb d) - x₀) := by
          change (u : Amb d) - R⁻¹ • x₀ = _; rw [smul_sub, smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul]
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), inv_mul_eq_div]
        exact div_le_div_of_nonneg_right h1 hR_pos.le
      exact le_min h2 (hT.trans (le_max_right _ _))
    have hpk_le := hpk x0S (r / R) rad A_net (div_pos hr_pos hR_pos) hrR_le2 hrR_le_rad hmem_ball hA_sep
    have hrat : rad / (r / R) ≤ max 1 (T_supp / r) := by
      have h1 : rad ≤ max (r / R) (T_supp / R) := min_le_right _ _
      calc rad / (r / R) ≤ max (r / R) (T_supp / R) / (r / R) := div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ max 1 (T_supp / r) := by
            rw [div_le_iff₀ (div_pos hr_pos hR_pos)]
            refine max_le ?_ ?_
            · calc r / R = 1 * (r / R) := (one_mul _).symm
                _ ≤ max 1 (T_supp / r) * (r / R) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
            · calc T_supp / R = (T_supp / r) * (r / R) := by field_simp [hr_pos.ne', hR_pos.ne']
                _ ≤ max 1 (T_supp / r) * (r / R) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have h2 : rad / (r / R) ≤ 2 * max 1 (T_supp / r) := by linarith [le_max_left (1 : ℝ) (T_supp / r)]
    calc (A_net.card : ℝ) ≤ C_pk * (rad / (r / R)) ^ d := hpk_le
      _ ≤ C_pk * (2 * max 1 (T_supp / r)) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 d) hC_pk.le
      _ = C_pk * (2 : ℝ) ^ d * (max 1 (T_supp / r)) ^ d := by rw [mul_pow]; ring
  have hC1 : 0 ≤ C₁ := hE₁.2.1
  have hC2 : 0 ≤ C₂ := hE₂.2.1
  rw [hdecomp]
  calc |∑ u ∈ A_net, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => ζ u a * η u b * H a b)|
      ≤ ∑ u ∈ A_net, |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => ζ u a * η u b * H a b)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ A_net, (C_pair * C₁ * C₂ * M_H * r ^ (2 * ((d : ℝ) - p))) := Finset.sum_le_sum hterm_bd
    _ = (A_net.card : ℝ) * (C_pair * C₁ * C₂ * M_H * r ^ (2 * ((d : ℝ) - p))) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_pk * (2 : ℝ) ^ d * (max 1 (T_supp / r)) ^ d) * (C_pair * C₁ * C₂ * M_H * r ^ (2 * ((d : ℝ) - p))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (C_pk * (2 : ℝ) ^ d * C_pair) * C₁ * C₂ * M_H * (max 1 (T_supp / r)) ^ d * r ^ (2 * ((d : ℝ) - p)) := by ring
    _ ≤ C_sh * C₁ * C₂ * M_H * (max 1 (T_supp / r)) ^ d * r ^ (2 * ((d : ℝ) - p)) := by
        have : C_pk * (2 : ℝ) ^ d * C_pair ≤ C_sh := le_max_right _ _
        have hnn : 0 ≤ C₁ * C₂ * M_H * (max 1 (T_supp / r)) ^ d * r ^ (2 * ((d : ℝ) - p)) := by positivity
        nlinarith

/-- Joint `k ≤ 2 * m` derivative bound for a shell stress kernel
`H(a, b) = φ(a - b) * rieszShellK (s + 2) r (a - b) * ⟪A a (a - b), a - b⟫_ℝ`. -/
lemma stressShell_biv_deriv_bound {d : ℕ} (s : ℝ) (m : ℕ) (C_rat : ℝ) (hC_rat : 1 ≤ C_rat) :
    ∃ C_biv : ℝ, 1 ≤ C_biv ∧
      ∀ {r T B M_φ : ℝ} (_ : 0 < r) (_ : 0 < T) (_ : r ≤ C_rat * T) (_ : 0 ≤ B) (_ : 0 ≤ M_φ)
        {φ : Amb d → ℝ} (_ : ContDiff ℝ ((2 * m : ℕ) : ℕ) φ)
        (_ : ∀ k ≤ 2 * m, ∀ w : Amb d, ‖iteratedFDeriv ℝ k φ w‖ ≤ M_φ * r ^ (-(k : ℝ)))
        {A : Amb d → (Amb d →L[ℝ] Amb d)} (_ : ContDiff ℝ ((2 * m : ℕ) : ℕ) A)
        (_ : ∀ k ≤ 2 * m, ∀ y : Amb d, ‖iteratedFDeriv ℝ k A y‖ ≤ B * T ^ (-(k : ℝ))),
        let H : Amb d → Amb d → ℝ := fun a b =>
          φ (a - b) * rieszShellK (s + 2) r (a - b) * ⟪A a (a - b), a - b⟫_ℝ
        ContDiff ℝ ((2 * m : ℕ) : ℕ) (Function.uncurry H) ∧
        (∀ a : Amb d, H a a = 0) ∧
        (∀ a b : Amb d, 2 * r < ‖a - b‖ → H a b = 0) ∧
        (∀ k ≤ 2 * m, ∀ q : Amb d × Amb d,
          ‖iteratedFDeriv ℝ k (Function.uncurry H) q‖ ≤ C_biv * M_φ * B * r ^ (-s) * r ^ (-(k : ℝ))) := by
  obtain ⟨C_rsh, hC_rsh, hrsh⟩ := rieszShellK_iteratedFDeriv_bound (d := d) (s + 2) (2 * m)
  set K2m : ℝ := (2 ^ (2 * m) : ℝ)
  set C_biv : ℝ := max 1 (K2m * (K2m * (2 : ℝ) ^ (2 * m) * (C_rsh * (2 : ℝ) ^ (2 * m))) *
    (K2m * (K2m * C_rat ^ (2 * m) * 4) * 4))
  refine ⟨C_biv, le_max_left _ _, fun {r T B M_φ} hr hT hrT hB hMφ {φ} hφ_cd hφ_bd {A} hA_cd hA_bd => ?_⟩
  intro H
  let L_sub : Amb d × Amb d →L[ℝ] Amb d :=
    ContinuousLinearMap.fst ℝ (Amb d) (Amb d) - ContinuousLinearMap.snd ℝ (Amb d) (Amb d)
  have hL_sub_n : ‖L_sub‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun q => by
    change ‖q.1 - q.2‖ ≤ 2 * ‖q‖
    calc ‖q.1 - q.2‖ ≤ ‖q.1‖ + ‖q.2‖ := norm_sub_le _ _
      _ ≤ ‖q‖ + ‖q‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * ‖q‖ := by ring
  have hfst_n : ‖ContinuousLinearMap.fst ℝ (Amb d) (Amb d)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simp [Prod.norm_def]
  have hφp_cd : ContDiff ℝ ((2 * m : ℕ) : ℕ) (fun q : Amb d × Amb d => φ (q.1 - q.2)) :=
    hφ_cd.comp (contDiff_fst.sub contDiff_snd)
  have hrsh_cd0 : ContDiff ℝ ((2 * m : ℕ) : ℕ) (rieszShellK (d := d) (s + 2) r) :=
    (rieszShellK_contDiff (d := d) hr).of_le (WithTop.coe_le_coe.mpr (le_top : ((2 * m : ℕ) : ℕ∞) ≤ ⊤))
  have hrsh_cd : ContDiff ℝ ((2 * m : ℕ) : ℕ) (fun q : Amb d × Amb d => rieszShellK (s + 2) r (q.1 - q.2)) :=
    hrsh_cd0.comp (contDiff_fst.sub contDiff_snd)
  have hAp_cd : ContDiff ℝ ((2 * m : ℕ) : ℕ) (fun q : Amb d × Amb d => A q.1) := hA_cd.comp contDiff_fst
  have hsub_cd : ContDiff ℝ ((2 * m : ℕ) : ℕ) (fun q : Amb d × Amb d => q.1 - q.2) := contDiff_fst.sub contDiff_snd
  have hquad_cd : ContDiff ℝ ((2 * m : ℕ) : ℕ) (fun q : Amb d × Amb d => ⟪A q.1 (q.1 - q.2), q.1 - q.2⟫_ℝ) :=
    (hAp_cd.clm_apply hsub_cd).inner ℝ hsub_cd
  have hH_cd : ContDiff ℝ ((2 * m : ℕ) : ℕ) (Function.uncurry H) :=
    (hφp_cd.mul hrsh_cd).mul hquad_cd
  refine ⟨hH_cd, fun a => by simp [H], fun a b hab => by
      dsimp only [H]; rw [rieszShellK_supp (by linarith) (Or.inr hab.le), mul_zero, zero_mul],
    fun k hk q => ?_⟩
  by_cases hfar : 2 * r < ‖q.1 - q.2‖
  · have hopen : IsOpen {p : Amb d × Amb d | 2 * r < ‖p.1 - p.2‖} :=
      isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.sub continuous_snd))
    have hev : Function.uncurry H =ᶠ[𝓝 q] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hfar) fun p hp => by
        dsimp only [Function.uncurry, H]
        rw [rieszShellK_supp (by linarith) (Or.inr (show 2 * r ≤ ‖p.1 - p.2‖ from hp.le)), mul_zero, zero_mul]
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
    cases k with
    | zero => simp; positivity
    | succ k' => rw [iteratedFDeriv_const_zero_of_pos (by omega), norm_zero]; positivity
  · push Not at hfar
    have hφp_bd : ∀ i ≤ 2 * m, ‖iteratedFDeriv ℝ i (fun p : Amb d × Amb d => φ (p.1 - p.2)) q‖ ≤
        (M_φ * (2 : ℝ) ^ (2 * m)) * r ^ (-(i : ℝ)) := fun i hi => by
      have h1 := Part4bGeomOps.norm_iteratedFDeriv_comp_clm_le_of_open isOpen_univ
        hφ_cd.contDiffOn L_sub hL_sub_n (x := q) (Set.mem_univ (q.1 - q.2)) (k := i) (by exact_mod_cast hi)
      calc ‖iteratedFDeriv ℝ i (fun p : Amb d × Amb d => φ (p.1 - p.2)) q‖
          ≤ (M_φ * r ^ (-(i : ℝ))) * (2 : ℝ) ^ i := h1.trans (mul_le_mul_of_nonneg_right (hφ_bd i hi _) (by positivity))
        _ ≤ (M_φ * r ^ (-(i : ℝ))) * (2 : ℝ) ^ (2 * m) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
        _ = (M_φ * (2 : ℝ) ^ (2 * m)) * r ^ (-(i : ℝ)) := by ring
    have hrsh_bd : ∀ i ≤ 2 * m, ‖iteratedFDeriv ℝ i (fun p : Amb d × Amb d => rieszShellK (s + 2) r (p.1 - p.2)) q‖ ≤
        (C_rsh * (2 : ℝ) ^ (2 * m) * r ^ (-(s + 2))) * r ^ (-(i : ℝ)) := fun i hi => by
      have h1 := Part4bGeomOps.norm_iteratedFDeriv_comp_clm_le_of_open isOpen_univ
        hrsh_cd0.contDiffOn L_sub hL_sub_n (x := q) (Set.mem_univ (q.1 - q.2)) (k := i) (by exact_mod_cast hi)
      have h2 := hrsh hr i hi (q.1 - q.2)
      calc ‖iteratedFDeriv ℝ i (fun p : Amb d × Amb d => rieszShellK (s + 2) r (p.1 - p.2)) q‖
          ≤ (C_rsh * r ^ (-(s + 2)) * r ^ (-(i : ℝ))) * (2 : ℝ) ^ i :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
        _ ≤ (C_rsh * r ^ (-(s + 2)) * r ^ (-(i : ℝ))) * (2 : ℝ) ^ (2 * m) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
        _ = (C_rsh * (2 : ℝ) ^ (2 * m) * r ^ (-(s + 2))) * r ^ (-(i : ℝ)) := by ring
    have hpre_bd : ∀ i ≤ 2 * m, ‖iteratedFDeriv ℝ i (fun p : Amb d × Amb d => φ (p.1 - p.2) * rieszShellK (s + 2) r (p.1 - p.2)) q‖ ≤
        (K2m * (M_φ * (2 : ℝ) ^ (2 * m)) * (C_rsh * (2 : ℝ) ^ (2 * m) * r ^ (-(s + 2)))) * r ^ (-(i : ℝ)) := fun i hi =>
      (Part4bGeomOps.norm_iteratedFDerivWithin_bilin_rescaled (ContinuousLinearMap.mul ℝ ℝ) isOpen_univ
        (Set.mem_univ q) hr (by positivity) (by positivity) hφp_cd.contDiffOn hrsh_cd.contDiffOn hφp_bd hrsh_bd hi).trans
        (mul_le_mul_of_nonneg_right (by
          have hm1 : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a =>
            ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg a)) fun b => by rw [one_mul]; simp [Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm1 (by positivity)) (by positivity)) (by positivity)).trans_eq (by dsimp only [K2m]; ring))
          (by positivity))
    have hAp_bd : ∀ i ≤ 2 * m, ‖iteratedFDeriv ℝ i (fun p : Amb d × Amb d => A p.1) q‖ ≤
        (B * C_rat ^ (2 * m)) * r ^ (-(i : ℝ)) := fun i hi => by
      have h1 := Part4bGeomOps.norm_iteratedFDeriv_comp_clm_le_of_open isOpen_univ
        hA_cd.contDiffOn (ContinuousLinearMap.fst ℝ (Amb d) (Amb d)) hfst_n (x := q) (Set.mem_univ q.1) (k := i) (by exact_mod_cast hi)
      have hpow : T ^ (-(i : ℝ)) ≤ C_rat ^ (2 * m) * r ^ (-(i : ℝ)) := by
        have hle := Real.rpow_le_rpow_of_nonpos hr hrT (neg_nonpos.mpr (Nat.cast_nonneg i))
        rw [Real.mul_rpow (by linarith) hT.le] at hle
        have h1' : T ^ (-(i : ℝ)) ≤ C_rat ^ i * r ^ (-(i : ℝ)) := by
          calc T ^ (-(i : ℝ)) = C_rat ^ i * (C_rat ^ (-(i : ℝ)) * T ^ (-(i : ℝ))) := by
                rw [← Real.rpow_natCast C_rat i, ← mul_assoc, ← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero, one_mul]
            _ ≤ C_rat ^ i * r ^ (-(i : ℝ)) := mul_le_mul_of_nonneg_left hle (by positivity)
        exact h1'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC_rat hi) (by positivity))
      rw [one_pow, mul_one] at h1
      calc ‖iteratedFDeriv ℝ i (fun p : Amb d × Amb d => A p.1) q‖
          ≤ B * T ^ (-(i : ℝ)) := h1.trans (hA_bd i hi q.1)
        _ ≤ B * (C_rat ^ (2 * m) * r ^ (-(i : ℝ))) := mul_le_mul_of_nonneg_left hpow hB
        _ = (B * C_rat ^ (2 * m)) * r ^ (-(i : ℝ)) := by ring
    have hsub_bd : ∀ i ≤ 2 * m, ‖iteratedFDeriv ℝ i (fun p : Amb d × Amb d => p.1 - p.2) q‖ ≤
        (4 * r) * r ^ (-(i : ℝ)) := fun i _ => by
      change ‖iteratedFDeriv ℝ i L_sub q‖ ≤ _
      cases i with
      | zero => rw [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]; change ‖q.1 - q.2‖ ≤ 4 * r; linarith
      | succ i' => cases i' with
        | zero =>
          rw [norm_iteratedFDeriv_one, L_sub.fderiv, show (-(1 : ℕ) : ℝ) = -1 by simp, Real.rpow_neg_one,
            show 4 * r * r⁻¹ = 4 by field_simp [hr.ne']]
          linarith [hL_sub_n]
        | succ i'' =>
          have h0 : iteratedFDeriv ℝ (i'' + 2) L_sub q = 0 := by
            rw [show i'' + 2 = (i'' + 1) + 1 from rfl, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
              show fderiv ℝ L_sub = fun _ => L_sub from funext fun _ => L_sub.fderiv, iteratedFDeriv_const_zero_of_pos (by omega)]
            exact LinearIsometryEquiv.map_zero _
          rw [h0, norm_zero]; positivity
    have happ_bd : ∀ i ≤ 2 * m, ‖iteratedFDeriv ℝ i (fun p : Amb d × Amb d => A p.1 (p.1 - p.2)) q‖ ≤
        (K2m * (B * C_rat ^ (2 * m)) * (4 * r)) * r ^ (-(i : ℝ)) := fun i hi =>
      Part4bGeomOps.norm_iteratedFDerivWithin_clm_apply_rescaled isOpen_univ (Set.mem_univ q) hr
        (by positivity) (by positivity) hAp_cd.contDiffOn hsub_cd.contDiffOn hAp_bd hsub_bd hi
    have hquad_bd : ∀ i ≤ 2 * m, ‖iteratedFDeriv ℝ i (fun p : Amb d × Amb d => ⟪A p.1 (p.1 - p.2), p.1 - p.2⟫_ℝ) q‖ ≤
        (K2m * (K2m * (B * C_rat ^ (2 * m)) * (4 * r)) * (4 * r)) * r ^ (-(i : ℝ)) := fun i hi =>
      Part4bGeomOps.norm_iteratedFDerivWithin_inner_rescaled isOpen_univ (Set.mem_univ q) hr
        (by positivity) (by positivity) (hAp_cd.clm_apply hsub_cd).contDiffOn hsub_cd.contDiffOn happ_bd hsub_bd hi
    have htot := Part4bGeomOps.norm_iteratedFDerivWithin_bilin_rescaled (ContinuousLinearMap.mul ℝ ℝ) isOpen_univ
      (Set.mem_univ q) hr (by positivity) (by positivity) (hφp_cd.mul hrsh_cd).contDiffOn hquad_cd.contDiffOn
      hpre_bd hquad_bd hk
    have hm1 : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a =>
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg a)) fun b => by rw [one_mul]; simp [Real.norm_eq_abs]
    have hpow_r : r ^ (-(s + 2)) * (r * r) = r ^ (-s) := by
      rw [← sq, ← Real.rpow_natCast r 2, ← Real.rpow_add hr]; congr 1; push_cast; ring
    refine htot.trans ?_
    calc (‖ContinuousLinearMap.mul ℝ ℝ‖ * K2m *
            (K2m * (M_φ * (2 : ℝ) ^ (2 * m)) * (C_rsh * (2 : ℝ) ^ (2 * m) * r ^ (-(s + 2)))) *
            (K2m * (K2m * (B * C_rat ^ (2 * m)) * (4 * r)) * (4 * r))) * r ^ (-(k : ℝ))
        ≤ (1 * K2m *
            (K2m * (M_φ * (2 : ℝ) ^ (2 * m)) * (C_rsh * (2 : ℝ) ^ (2 * m) * r ^ (-(s + 2)))) *
            (K2m * (K2m * (B * C_rat ^ (2 * m)) * (4 * r)) * (4 * r))) * r ^ (-(k : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm1 (by positivity)) (by positivity))
              (by positivity))
            (by positivity)
      _ = (K2m * (K2m * (2 : ℝ) ^ (2 * m) * (C_rsh * (2 : ℝ) ^ (2 * m))) *
            (K2m * (K2m * C_rat ^ (2 * m) * 4) * 4)) * M_φ * B * (r ^ (-(s + 2)) * (r * r)) * r ^ (-(k : ℝ)) := by ring
      _ = (K2m * (K2m * (2 : ℝ) ^ (2 * m) * (C_rsh * (2 : ℝ) ^ (2 * m))) *
            (K2m * (K2m * C_rat ^ (2 * m) * 4) * 4)) * M_φ * B * r ^ (-s) * r ^ (-(k : ℝ)) := by rw [hpow_r]
      _ ≤ C_biv * M_φ * B * r ^ (-s) * r ^ (-(k : ℝ)) := by
          have : K2m * (K2m * (2 : ℝ) ^ (2 * m) * (C_rsh * (2 : ℝ) ^ (2 * m))) *
              (K2m * (K2m * C_rat ^ (2 * m) * 4) * 4) ≤ C_biv := le_max_right _ _
          have hnn : 0 ≤ M_φ * B * r ^ (-s) * r ^ (-(k : ℝ)) := by positivity
          nlinarith

/-- Volume and discrete point-count bounds in a ball `Metric.closedBall x₀ r_b` on `S_R^d`. -/
lemma ball_vol_and_pts_card_bounds {d : ℕ} (hd : 2 ≤ d) {c_sep : ℝ} (hc_sep : 0 < c_sep) :
    ∃ (C_vol C_cnt : ℝ), 1 ≤ C_vol ∧ 1 ≤ C_cnt ∧
      ∀ {N : ℕ} {x : Fin N → S d} {s p C_cov C_sc : ℝ} {m_ord : ℕ},
        SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x →
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        ∀ {x₀ : Amb d}, ‖x₀‖ = R →
          ∀ {T_supp : ℝ}, 1 ≤ T_supp →
            (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ Metric.closedBall x₀ T_supp} ≤
              C_vol * T_supp ^ d ∧
            ∀ {r_b : ℝ}, 1 ≤ r_b → r_b ≤ 3 * T_supp →
              ((Finset.univ.filter (fun i : Fin N =>
                R • (x i : Amb d) ∈ Metric.closedBall x₀ r_b)).card : ℝ) ≤
              C_cnt * T_supp ^ d := by
  obtain ⟨c1_cap, c2_cap, hc1_cap, hc2_cap, hcap⟩ := capArea_bounds hd
  obtain ⟨C_pk, hC_pk, hpk⟩ := packing_card_le_ball hd
  set C_vol : ℝ := max 1 (c2_cap * (2 : ℝ) ^ d)
  set C_cnt : ℝ := C_pk * (2 : ℝ) ^ d * (2 / min (c_sep / 2) 1) ^ d + 1
  refine ⟨C_vol, C_cnt, le_max_left _ _, by dsimp only [C_cnt]; linarith [show 0 ≤ C_pk * (2 : ℝ) ^ d * (2 / min (c_sep / 2) 1) ^ d by positivity],
    fun {N x s p C_cov C_sc m_ord} hcfg => ?_⟩
  intro R x₀ hx₀ T_supp hTs1
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hTs_pos : 0 < T_supp := by linarith
  let x0S : S d := ⟨R⁻¹ • x₀, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), hx₀, inv_mul_cancel₀ hR_pos.ne'])⟩
  constructor
  · by_cases hTs2R : T_supp ≤ 2 * R
    · have hset : {y : S d | R • (y : Amb d) ∈ Metric.closedBall x₀ T_supp} =
          {y : S d | ‖(y : Amb d) - (x0S : Amb d)‖ ≤ T_supp / R} := by
        ext y; simp only [Metric.mem_closedBall, dist_eq_norm]
        change ‖R • (y : Amb d) - x₀‖ ≤ T_supp ↔ ‖(y : Amb d) - R⁻¹ • x₀‖ ≤ T_supp / R
        rw [show (y : Amb d) - R⁻¹ • x₀ = R⁻¹ • (R • (y : Amb d) - x₀) by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul],
          norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), inv_mul_eq_div, div_le_div_iff_of_pos_right hR_pos]
      have hcap_b := hcap (T_supp / R) (by positivity) ((div_le_iff₀ hR_pos).mpr hTs2R)
      have hcap_nn : 0 ≤ capArea d (T_supp / R) / capArea d 2 :=
        (by positivity : 0 ≤ c1_cap * (T_supp / R) ^ d).trans hcap_b.1
      rw [hset, Measure.real, sigma_closedBall_eq_capArea hd x0S (by positivity) ((div_le_iff₀ hR_pos).mpr hTs2R),
        ENNReal.toReal_ofReal hcap_nn]
      have hcap_hi := hcap_b.2
      calc (N : ℝ) * (capArea d (T_supp / R) / capArea d 2)
          ≤ (N : ℝ) * (c2_cap * (T_supp / R) ^ d) := mul_le_mul_of_nonneg_left hcap_hi (Nat.cast_nonneg N)
        _ = c2_cap * ((N : ℝ) / R ^ d) * T_supp ^ d := by rw [div_pow]; ring
        _ = c2_cap * T_supp ^ d := by
            have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hcfg.hN; omega)
            rw [scaleR_pow_d (by omega) hcfg.hN, div_self hN_ne, mul_one]
        _ ≤ C_vol * T_supp ^ d := mul_le_mul_of_nonneg_right (by
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
            calc c2_cap = c2_cap * 1 := (mul_one _).symm
              _ ≤ c2_cap * (2 : ℝ) ^ d := mul_le_mul_of_nonneg_left h1 hc2_cap.le
              _ ≤ C_vol := le_max_right _ _) (by positivity)
    · push Not at hTs2R
      have hprob : (sigma d).real {y : S d | R • (y : Amb d) ∈ Metric.closedBall x₀ T_supp} ≤ 1 := by
        rw [← show (sigma d).real Set.univ = 1 by rw [Measure.real, measure_univ, ENNReal.toReal_one]]
        exact measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
      have hNR : (N : ℝ) = R ^ d := (scaleR_pow_d (by omega) hcfg.hN).symm
      calc (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ Metric.closedBall x₀ T_supp}
          ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hprob (Nat.cast_nonneg N)
        _ = R ^ d := by rw [mul_one, hNR]
        _ ≤ T_supp ^ d := pow_le_pow_left₀ hR_pos.le (by linarith) d
        _ ≤ C_vol * T_supp ^ d := by
            have : 1 ≤ C_vol := le_max_left _ _
            nlinarith [pow_nonneg hTs_pos.le d]
  · intro r_b hrb1 hrb3
    have hR_ge1 : 1 ≤ R := scaleR_ge_one hcfg.hN
    set I_b := Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ Metric.closedBall x₀ r_b)
    set F_b : Finset (S d) := I_b.image x
    have hinj : Function.Injective x := fun i j hij => by
      by_contra hne; have hsep := sep_rescaled hcfg hne; dsimp only at hsep
      rw [hij, sub_self, norm_zero] at hsep; linarith
    have hceq : I_b.card = F_b.card := (Finset.card_image_of_injOn hinj.injOn).symm
    rw [hceq]
    set r0 : ℝ := min (c_sep / 2) 1
    have hr0_pos : 0 < r0 := lt_min (by positivity) one_pos
    have hr0_le1 : r0 ≤ 1 := min_le_right _ _
    have hr0_le_sep : r0 ≤ c_sep := (min_le_left _ _).trans (by linarith)
    set rad : ℝ := min 2 (max (r0 / R) (r_b / R))
    have hrad_le2 : rad ≤ 2 := min_le_left _ _
    have hr0R_le2 : r0 / R ≤ 2 := (div_le_iff₀ hR_pos).mpr (by linarith)
    have hr0R_le : r0 / R ≤ rad := le_min hr0R_le2 (le_max_left _ _)
    have hmem_F : ∀ u ∈ F_b, ‖(u : Amb d) - (x0S : Amb d)‖ ≤ rad := fun u hu => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      have hi' : ‖R • (x i : Amb d) - x₀‖ ≤ r_b := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using (Finset.mem_filter.mp hi).2
      have h2 : ‖(x i : Amb d) - (x0S : Amb d)‖ ≤ 2 := by
        have := norm_sub_le (x i : Amb d) (x0S : Amb d)
        rw [mem_sphere_zero_iff_norm.mp (x i).2, mem_sphere_zero_iff_norm.mp x0S.2] at this; linarith
      have hrb_div : ‖(x i : Amb d) - (x0S : Amb d)‖ ≤ r_b / R := by
        have heq : (x i : Amb d) - (x0S : Amb d) = R⁻¹ • (R • (x i : Amb d) - x₀) := by
          change (x i : Amb d) - R⁻¹ • x₀ = _; rw [smul_sub, smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul]
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), inv_mul_eq_div]
        exact div_le_div_of_nonneg_right hi' hR_pos.le
      exact le_min h2 (hrb_div.trans (le_max_right _ _))
    have hsep_F : ∀ u ∈ F_b, ∀ v ∈ F_b, u ≠ v → r0 / R ≤ ‖(u : Amb d) - (v : Amb d)‖ := fun u hu v hv huv => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      have hsep : c_sep ≤ ‖R • (x i : Amb d) - R • (x j : Amb d)‖ :=
        sep_rescaled hcfg (fun h => huv (congrArg x h))
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos] at hsep
      rw [div_le_iff₀ hR_pos]; linarith [hr0_le_sep]
    have hpk_F := hpk x0S (r0 / R) rad F_b (div_pos hr0_pos hR_pos) hr0R_le2 hr0R_le hmem_F hsep_F
    have hrat' : rad / (r0 / R) ≤ 2 * (2 / r0) * T_supp := by
      have h1 : rad ≤ max (r0 / R) (r_b / R) := min_le_right _ _
      have h2 : rad / (r0 / R) ≤ max 1 (r_b / r0) := by
        calc rad / (r0 / R) ≤ max (r0 / R) (r_b / R) / (r0 / R) := div_le_div_of_nonneg_right h1 (by positivity)
          _ ≤ max 1 (r_b / r0) := by
              rw [div_le_iff₀ (div_pos hr0_pos hR_pos)]
              refine max_le ?_ ?_
              · calc r0 / R = 1 * (r0 / R) := (one_mul _).symm
                  _ ≤ max 1 (r_b / r0) * (r0 / R) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
              · calc r_b / R = (r_b / r0) * (r0 / R) := by field_simp [hr0_pos.ne', hR_pos.ne']
                  _ ≤ max 1 (r_b / r0) * (r0 / R) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      have h3 : 1 ≤ T_supp / r0 := by rw [one_le_div hr0_pos]; linarith [hr0_le1, hTs1]
      have h4 : r_b / r0 ≤ 3 * T_supp / r0 := div_le_div_of_nonneg_right hrb3 hr0_pos.le
      have h5 : max 1 (r_b / r0) ≤ 3 * T_supp / r0 :=
        max_le (by rw [mul_div_assoc]; linarith [h3, show 0 ≤ T_supp / r0 by positivity]) h4
      have h6 : 3 * T_supp / r0 ≤ 4 * T_supp / r0 := by
        have hpos : 0 ≤ T_supp / r0 := by positivity
        linarith [show 3 * T_supp / r0 = 3 * (T_supp / r0) by ring,
                  show 4 * T_supp / r0 = 4 * (T_supp / r0) by ring]
      calc rad / (r0 / R) ≤ 3 * T_supp / r0 := h2.trans h5
        _ ≤ 4 * T_supp / r0 := h6
        _ = 2 * (2 / r0) * T_supp := by ring
    calc (F_b.card : ℝ) ≤ C_pk * (rad / (r0 / R)) ^ d := hpk_F
      _ ≤ C_pk * (2 * (2 / r0) * T_supp) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat' d) hC_pk.le
      _ = (C_pk * (2 : ℝ) ^ d * (2 / r0) ^ d) * T_supp ^ d := by rw [mul_pow, mul_pow]; ring
      _ ≤ C_cnt * T_supp ^ d := mul_le_mul_of_nonneg_right
          (by change C_pk * (2 : ℝ) ^ d * (2 / min (c_sep / 2) 1) ^ d ≤
                C_pk * (2 : ℝ) ^ d * (2 / min (c_sep / 2) 1) ^ d + 1
              exact le_add_of_nonneg_right zero_le_one) (by positivity)

/-- Macroscopic POU bound for a single large shell `(3/8)*R < rk` using `r_pou = 1/2`. -/
private lemma stressOp_big_shell_pou_bound {d : ℕ} (hd : 2 ≤ d) (m_ord : ℕ) :
    ∃ C_big_one : ℝ, 1 ≤ C_big_one ∧
      ∀ {N : ℕ} {x : Fin N → S d} {s p C_sc : ℝ} (_ : 2 ≤ N) (_ : 0 < s) (_ : 0 < p)
        (_ : HasClippedCount d N N x p m_ord C_sc Set.univ)
        {x₀ : Amb d} (_ : ‖x₀‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {rk M_k : ℝ} (_ : 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) < 8 * rk) (_ : 0 ≤ M_k)
        {Hk : Amb d → Amb d → ℝ}
        (_ : ContDiff ℝ ((2 * m_ord : ℕ) : ℕ) (Function.uncurry Hk))
        (_ : ∀ a : Amb d, Hk a a = 0)
        (_ : ∀ l ≤ 2 * m_ord, ∀ q : Amb d × Amb d,
          ‖iteratedFDeriv ℝ l (Function.uncurry Hk) q‖ ≤ (M_k * rk ^ (-s)) * rk ^ (-(l : ℝ))),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let a_exp : ℝ := 2 * p - ((d : ℝ) - s)
        |ptsDoubleOn d N N N x x Set.univ Set.univ Hk| ≤
          C_big_one * (8 / 3 : ℝ) ^ s * C_sc * C_sc * M_k * R ^ ((d : ℝ) - a_exp) := by
  obtain ⟨C_pou, hC_pou, hpou⟩ := exists_sphere_pou hd m_ord
  obtain ⟨C_pk, hC_pk, hpk⟩ := packing_card_le_ball hd
  set C_pair : ℝ := (2 ^ m_ord : ℝ) ^ 2 * (C_pou * (4 ^ m_ord : ℝ)) ^ 2 *
    (16 / 3 : ℝ) ^ (2 * m_ord) * (2 : ℝ) ^ (2 * (d : ℝ))
  set C_big_one : ℝ := max 1 ((C_pk * (5 : ℝ) ^ d) ^ 2 * C_pair)
  refine ⟨C_big_one, le_max_left _ _, fun {N x s p C_sc} hN hs_pos hp_pos hcc_u {x₀} hx₀ {rk M_k} h3R_lt hMk {Hk} hcd h0 hbd => ?_⟩
  intro R a_exp
  have hR_pos : 0 < R := scaleR_pos hN
  have hR_ge1 : 1 ≤ R := scaleR_ge_one hN
  have h2R_pos : 0 < 2 * R := by positivity
  have hrk_pos : 0 < rk := by linarith
  have hCsc_nn : 0 ≤ C_sc := hcc_u.2.1
  obtain ⟨A_net, ζ, _, hA_sep, hζ_cd, hζ_supp, _, hζ_sum, hζ_bd⟩ :=
    hpou Set.univ R (1 / 2) hR_pos (by norm_num) (by norm_num)
  have hcard_net : (A_net.card : ℝ) ≤ C_pk * (5 : ℝ) ^ d := by
    let x0S : S d := ⟨R⁻¹ • x₀, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), hx₀, inv_mul_cancel₀ hR_pos.ne'])⟩
    have hmem2 : ∀ u ∈ A_net, ‖(u : Amb d) - (x0S : Amb d)‖ ≤ 2 := fun u _ => by
      have := norm_sub_le (u : Amb d) (x0S : Amb d)
      rw [mem_sphere_zero_iff_norm.mp u.2, mem_sphere_zero_iff_norm.mp x0S.2] at this; linarith
    have hpk2 := hpk x0S (1 / 2) 2 A_net (by norm_num) (by norm_num) (by norm_num) hmem2 hA_sep
    refine hpk2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) / (1 / 2) ≤ 5) d) hC_pk.le)
  have hdecomp_uv : ptsDoubleOn d N N N x x Set.univ Set.univ Hk =
      ∑ u ∈ A_net, ∑ v ∈ A_net, ptsDoubleOn d N N N x x Set.univ Set.univ (fun a b => ζ u a * ζ v b * Hk a b) := by
    have hinner : ∀ u ∈ A_net, ptsDoubleOn d N N N x x Set.univ Set.univ (fun a b => ζ u a * Hk a b) =
        ∑ v ∈ A_net, ptsDoubleOn d N N N x x Set.univ Set.univ (fun a b => ζ u a * ζ v b * Hk a b) := fun u _ => by
      rw [← ptsDoubleOn_finset_sum_cont MeasurableSet.univ MeasurableSet.univ A_net (fun v a b => ζ u a * ζ v b * Hk a b)
        (fun v _ => (((hζ_cd u).continuous.comp continuous_fst).mul ((hζ_cd v).continuous.comp continuous_snd)).mul hcd.continuous)]
      refine ptsDoubleOn_congr (fun y₁ y₂ _ _ _ => ?_) hd
      have hsum : (∑ v ∈ A_net, ζ u (R • (y₁ : Amb d)) * ζ v (R • (y₂ : Amb d)) * Hk (R • (y₁ : Amb d)) (R • (y₂ : Amb d))) =
          ζ u (R • (y₁ : Amb d)) * (∑ v ∈ A_net, ζ v (R • (y₂ : Amb d))) * Hk (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hsum, hζ_sum y₂ (Set.mem_univ _), mul_one]
    rw [← Finset.sum_congr rfl hinner,
      ← ptsDoubleOn_finset_sum_cont MeasurableSet.univ MeasurableSet.univ A_net (fun u a b => ζ u a * Hk a b)
        (fun u _ => ((hζ_cd u).continuous.comp continuous_fst).mul hcd.continuous)]
    refine ptsDoubleOn_congr (fun y₁ y₂ _ _ _ => ?_) hd
    rw [← Finset.sum_mul, hζ_sum y₁ (Set.mem_univ _), one_mul]
  have hpair_uv : ∀ u ∈ A_net, ∀ v ∈ A_net,
      |ptsDoubleOn d N N N x x Set.univ Set.univ (fun a b => ζ u a * ζ v b * Hk a b)| ≤
        C_pair * (8 / 3 : ℝ) ^ s * C_sc * C_sc * M_k * R ^ ((d : ℝ) - a_exp) := fun u hu v hv => by
    have hu_n : ‖R • (u : Amb d)‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp u.2, mul_one]
    have hv_n : ‖R • (v : Amb d)‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp v.2, mul_one]
    have hζ_b2 : ∀ w ∈ A_net, ∀ i ≤ m_ord, ∀ a : Amb d,
        ‖iteratedFDeriv ℝ i (ζ w) a‖ ≤ (C_pou * (4 ^ m_ord : ℝ)) * (2 * R) ^ (-(i : ℝ)) := fun w hw i hi a => by
      refine (hζ_bd w hw i hi a).trans ?_
      have hpow : ((1 / 2 : ℝ) * R) ^ (-(i : ℝ)) = (4 : ℝ) ^ i * (2 * R) ^ (-(i : ℝ)) := by
        rw [show (2 * R : ℝ) = 4 * ((1 / 2 : ℝ) * R) by ring]
        conv_rhs => rw [Real.mul_rpow (by norm_num) (by positivity)]
        rw [← Real.rpow_natCast (4 : ℝ) i, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4),
          (add_neg_cancel _), Real.rpow_zero, one_mul]
      rw [hpow]
      have h4le : (4 : ℝ) ^ i ≤ (4 ^ m_ord : ℝ) := by exact_mod_cast pow_le_pow_right₀ (by norm_num : 1 ≤ 4) hi
      calc C_pou * ((4 : ℝ) ^ i * (2 * R) ^ (-(i : ℝ)))
          = (C_pou * (4 : ℝ) ^ i) * (2 * R) ^ (-(i : ℝ)) := by ring
        _ ≤ (C_pou * (4 ^ m_ord : ℝ)) * (2 * R) ^ (-(i : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4le (by linarith)) (by positivity)
    have hHk_b2 : ∀ l ≤ 2 * m_ord, ∀ q : Amb d × Amb d,
        ‖iteratedFDeriv ℝ l (Function.uncurry Hk) q‖ ≤
          ((16 / 3 : ℝ) ^ (2 * m_ord) * (8 / 3 : ℝ) ^ s * M_k * R ^ (-s)) * (2 * R) ^ (-(l : ℝ)) := fun l hl q => by
      refine (hbd l hl q).trans ?_
      have hs_le : rk ^ (-s) ≤ (8 / 3 : ℝ) ^ s * R ^ (-s) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (3 / 8) * R) (by linarith : (3 / 8) * R ≤ rk) (by linarith : -s ≤ 0)
        rw [Real.mul_rpow (by norm_num) hR_pos.le,
          show ((3 / 8 : ℝ) ^ (-s)) = (8 / 3 : ℝ) ^ s by
            rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]; norm_num] at h1
        exact h1
      have hl_le : rk ^ (-(l : ℝ)) ≤ (16 / 3 : ℝ) ^ (2 * m_ord) * (2 * R) ^ (-(l : ℝ)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (3 / 16) * (2 * R))
          (by linarith : (3 / 16) * (2 * R) ≤ rk) (neg_nonpos.mpr (Nat.cast_nonneg l))
        rw [Real.mul_rpow (by norm_num) h2R_pos.le,
          show ((3 / 16 : ℝ) ^ (-(l : ℝ))) = (16 / 3 : ℝ) ^ l by
            rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), Real.rpow_natCast]; norm_num] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (by positivity))
      calc M_k * rk ^ (-s) * rk ^ (-(l : ℝ))
          ≤ M_k * ((8 / 3 : ℝ) ^ s * R ^ (-s)) * ((16 / 3 : ℝ) ^ (2 * m_ord) * (2 * R) ^ (-(l : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs_le hMk) hl_le (by positivity) (by positivity)
        _ = ((16 / 3 : ℝ) ^ (2 * m_ord) * (8 / 3 : ℝ) ^ s * M_k * R ^ (-s)) * (2 * R) ^ (-(l : ℝ)) := by ring
    have hpb := ptsDoubleOn_biv_pair_bound hcc_u hcc_u hu_n hv_n (by linarith) (by linarith : 2 * R ≤ 3 * R)
      (by positivity) (by positivity) (by positivity)
      ((hζ_cd u).of_le (by simp)) ((hζ_cd v).of_le (by simp))
      (fun a ha => hζ_supp u a (by linarith)) (fun b hb => hζ_supp v b (by linarith))
      (hζ_b2 u hu) (hζ_b2 v hv) hcd h0 hHk_b2
    refine hpb.trans ?_
    rw [Real.mul_rpow (by norm_num) hR_pos.le]
    have h2exp : (2 : ℝ) ^ (2 * ((d : ℝ) - p)) ≤ (2 : ℝ) ^ (2 * (d : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hRexp : R ^ (-s) * R ^ (2 * ((d : ℝ) - p)) = R ^ ((d : ℝ) - a_exp) := by
      rw [← Real.rpow_add hR_pos]; congr 1; dsimp only [a_exp]; ring
    calc (2 ^ m_ord : ℝ) ^ 2 * C_sc * C_sc * (C_pou * (4 ^ m_ord : ℝ)) * (C_pou * (4 ^ m_ord : ℝ)) *
            ((16 / 3 : ℝ) ^ (2 * m_ord) * (8 / 3 : ℝ) ^ s * M_k * R ^ (-s)) *
            ((2 : ℝ) ^ (2 * ((d : ℝ) - p)) * R ^ (2 * ((d : ℝ) - p)))
        ≤ (2 ^ m_ord : ℝ) ^ 2 * C_sc * C_sc * (C_pou * (4 ^ m_ord : ℝ)) * (C_pou * (4 ^ m_ord : ℝ)) *
            ((16 / 3 : ℝ) ^ (2 * m_ord) * (8 / 3 : ℝ) ^ s * M_k * R ^ (-s)) *
            ((2 : ℝ) ^ (2 * (d : ℝ)) * R ^ (2 * ((d : ℝ) - p))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2exp (by positivity)) (by positivity)
      _ = C_pair * (8 / 3 : ℝ) ^ s * C_sc * C_sc * M_k * (R ^ (-s) * R ^ (2 * ((d : ℝ) - p))) := by dsimp only [C_pair]; ring
      _ = C_pair * (8 / 3 : ℝ) ^ s * C_sc * C_sc * M_k * R ^ ((d : ℝ) - a_exp) := by rw [hRexp]
  rw [hdecomp_uv]
  calc |∑ u ∈ A_net, ∑ v ∈ A_net, ptsDoubleOn d N N N x x Set.univ Set.univ (fun a b => ζ u a * ζ v b * Hk a b)|
      ≤ ∑ u ∈ A_net, |∑ v ∈ A_net, ptsDoubleOn d N N N x x Set.univ Set.univ (fun a b => ζ u a * ζ v b * Hk a b)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ A_net, ∑ v ∈ A_net, |ptsDoubleOn d N N N x x Set.univ Set.univ (fun a b => ζ u a * ζ v b * Hk a b)| :=
        Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ A_net, ∑ _v ∈ A_net, (C_pair * (8 / 3 : ℝ) ^ s * C_sc * C_sc * M_k * R ^ ((d : ℝ) - a_exp)) :=
        Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hpair_uv u hu v hv
    _ = (A_net.card : ℝ) ^ 2 * (C_pair * (8 / 3 : ℝ) ^ s * C_sc * C_sc * M_k * R ^ ((d : ℝ) - a_exp)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (C_pk * (5 : ℝ) ^ d) ^ 2 * (C_pair * (8 / 3 : ℝ) ^ s * C_sc * C_sc * M_k * R ^ ((d : ℝ) - a_exp)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_net 2) (by positivity)
    _ = ((C_pk * (5 : ℝ) ^ d) ^ 2 * C_pair) * (8 / 3 : ℝ) ^ s * C_sc * C_sc * M_k * R ^ ((d : ℝ) - a_exp) := by ring
    _ ≤ C_big_one * (8 / 3 : ℝ) ^ s * C_sc * C_sc * M_k * R ^ ((d : ℝ) - a_exp) := by
        have hle : (C_pk * (5 : ℝ) ^ d) ^ 2 * C_pair ≤ C_big_one := le_max_right _ _
        have hnn : 0 ≤ (8 / 3 : ℝ) ^ s * C_sc * C_sc * M_k * R ^ ((d : ℝ) - a_exp) := by positivity
        nlinarith only [hle, hnn]

/-- Short-range helper for `stressOp_cutoff_diff_bound`. -/
private lemma stressOp_cutoff_diff_short_bound {d N : ℕ} (hd : 2 ≤ d)
    {s p c_sep C_cov C_sc : ℝ} {m_ord : ℕ} {x : Fin N → S d}
    (ha_pos : 0 < 2 * p - ((d : ℝ) - s))
    (hcfg : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
    {C_sh_dom C_vol C_cnt : ℝ} (hC_sh_dom : 0 < C_sh_dom) (hC_vol : 1 ≤ C_vol) (hC_cnt : 1 ≤ C_cnt)
    (hsh_dom : ∀ {n₁ n₂ : ℕ} {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d} {E₁ E₂ : Set (Amb d)},
      MeasurableSet E₁ → MeasurableSet E₂ →
      ∀ {M₁ M₂ V₁ M_sh : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ → 0 ≤ V₁ → 0 ≤ M_sh →
      ∀ {K_sh : Amb d → Amb d → ℝ},
      (let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
       (∀ y₁ y₂ : S d, R • (y₁ : Amb d) ∈ E₁ → R • (y₂ : Amb d) ∈ E₂ → y₁ ≠ y₂ →
         |K_sh (R • (y₁ : Amb d)) (R • (y₂ : Amb d))| ≤ M_sh * shortRieszK s (R • (y₁ : Amb d) - R • (y₂ : Amb d))) →
       (∀ i j : Fin n₁, i ≠ j → R • (pts₁ i : Amb d) ∈ E₁ → R • (pts₁ j : Amb d) ∈ E₁ →
         c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖) →
       (∀ i j : Fin n₂, i ≠ j → R • (pts₂ i : Amb d) ∈ E₂ → R • (pts₂ j : Amb d) ∈ E₂ →
         c_sep ≤ ‖R • (pts₂ i : Amb d) - R • (pts₂ j : Amb d)‖) →
       (∀ (i : Fin n₁) (j : Fin n₂), pts₁ i ≠ pts₂ j → R • (pts₁ i : Amb d) ∈ E₁ → R • (pts₂ j : Amb d) ∈ E₂ →
         c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₂ j : Amb d)‖) →
       ((Finset.univ.filter (fun i : Fin n₁ => R • (pts₁ i : Amb d) ∈ E₁)).card : ℝ) ≤ M₁ →
       ((Finset.univ.filter (fun j : Fin n₂ => R • (pts₂ j : Amb d) ∈ E₂)).card : ℝ) ≤ M₂ →
       (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ E₁} ≤ V₁ →
       |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K_sh| ≤ C_sh_dom * M_sh * (M₁ + M₂ + V₁)))
    {x₀ : Amb d} {W T' T_supp B : ℝ}
    (hW1 : 1 ≤ W) (hWT' : W ≤ T') (hTs1 : 1 ≤ T_supp) (hB : 0 ≤ B)
    (hvol_E : (N : ℝ) * (sigma d).real {y : S d | (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d) ∈ Metric.closedBall x₀ T_supp} ≤ C_vol * T_supp ^ d)
    (hcard_ball : ∀ {r_b : ℝ}, 1 ≤ r_b → r_b ≤ 3 * T_supp →
      ((Finset.univ.filter (fun i : Fin N => (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (x i : Amb d) ∈ Metric.closedBall x₀ r_b)).card : ℝ) ≤ C_cnt * T_supp ^ d)
    {A : Amb d → (Amb d →L[ℝ] Amb d)}
    (hA_supp : ∀ y : S d, T_supp < ‖(N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d) - x₀‖ →
      A ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d)) = 0)
    (hA_norm : ∀ y : Amb d, ‖A y‖ ≤ B) :
    let a_exp : ℝ := 2 * p - ((d : ℝ) - s)
    let K_sh : Amb d → Amb d → ℝ := fun a b =>
      (stressChi (‖a - b‖ / T') - stressChi (‖a - b‖ / W)) * stressChi ‖a - b‖ *
        ‖a - b‖ ^ (-s - 2) * ⟪A a (a - b), a - b⟫_ℝ
    |ptsDoubleOn d N N N x x Set.univ Set.univ K_sh| ≤
      (C_sh_dom * 2 * (C_cnt + C_cnt + C_vol) * (2 : ℝ) ^ a_exp) * B * T_supp ^ d * W ^ (-a_exp) := by
  intro a_exp K_sh
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hW_pos : 0 < W := by linarith
  have hT'_pos : 0 < T' := by linarith
  have hTs_pos : 0 < T_supp := by linarith
  have hK_sh_dom : ∀ a b : Amb d, |K_sh a b| ≤ (2 * B) * shortRieszK s (a - b) := fun a b => by
    by_cases hab : a = b
    · subst hab
      simp only [K_sh, shortRieszK, sub_self, norm_zero, ContinuousLinearMap.map_zero,
        inner_zero_left, mul_zero, abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (stressChi_nonneg _) (Real.rpow_nonneg le_rfl _))
    · have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
      have hcd : |stressChi (‖a - b‖ / T') - stressChi (‖a - b‖ / W)| ≤ 2 := by
        have h1 := stressChi_nonneg (‖a - b‖ / T'); have h2 := stressChi_le_one (‖a - b‖ / T')
        have h3 := stressChi_nonneg (‖a - b‖ / W); have h4 := stressChi_le_one (‖a - b‖ / W)
        rw [abs_le]; constructor <;> linarith
      have hinn : |⟪A a (a - b), a - b⟫_ℝ| ≤ B * ‖a - b‖ ^ 2 := by
        calc |⟪A a (a - b), a - b⟫_ℝ| ≤ ‖A a (a - b)‖ * ‖a - b‖ := abs_real_inner_le_norm _ _
          _ ≤ (B * ‖a - b‖) * ‖a - b‖ := mul_le_mul_of_nonneg_right
              (((A a).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA_norm a) (norm_nonneg _))) (norm_nonneg _)
          _ = B * ‖a - b‖ ^ 2 := by ring
      have hpow : ‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ 2 = ‖a - b‖ ^ (-s) := by
        rw [← Real.rpow_natCast ‖a - b‖ 2, ← Real.rpow_add hpos]; congr 1; push_cast; ring
      dsimp only [K_sh, shortRieszK]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (stressChi_nonneg _),
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (a - b)) _)]
      calc |stressChi (‖a - b‖ / T') - stressChi (‖a - b‖ / W)| * stressChi ‖a - b‖ *
              ‖a - b‖ ^ (-s - 2) * |⟪A a (a - b), a - b⟫_ℝ|
          ≤ 2 * stressChi ‖a - b‖ * ‖a - b‖ ^ (-s - 2) * (B * ‖a - b‖ ^ 2) := by
            have h1 := mul_le_mul_of_nonneg_right hcd (stressChi_nonneg ‖a - b‖)
            have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg (a - b)) (-s - 2))
            have hnn : 0 ≤ 2 * stressChi ‖a - b‖ * ‖a - b‖ ^ (-s - 2) :=
              mul_nonneg (mul_nonneg (by norm_num) (stressChi_nonneg _)) (Real.rpow_nonneg (norm_nonneg (a - b)) (-s - 2))
            exact mul_le_mul h2 hinn (abs_nonneg _) hnn
        _ = (2 * B) * (stressChi ‖a - b‖ * (‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ 2)) := by ring
        _ = (2 * B) * (stressChi ‖a - b‖ * ‖a - b‖ ^ (-s)) := by rw [hpow]
  by_cases hW2 : 2 ≤ W
  · have h0 : ptsDoubleOn d N N N x x Set.univ Set.univ K_sh = 0 := by
      rw [ptsDoubleOn_congr (K₂ := fun _ _ => 0) (fun y₁ y₂ _ _ _ => ?_) hd]
      · simp [ptsDoubleOn]
      · by_cases hd2 : 2 ≤ ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖
        · dsimp only [K_sh]; rw [stressChi_zero_of_two_le hd2, mul_zero, zero_mul, zero_mul]
        · push Not at hd2
          have h1T' : stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / T') = 1 :=
            stressChi_one_of_Icc (by positivity) ((div_le_one hT'_pos).mpr (by linarith))
          have h1W : stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / W) = 1 :=
            stressChi_one_of_Icc (by positivity) ((div_le_one hW_pos).mpr (by linarith))
          dsimp only [K_sh]; rw [h1T', h1W, sub_self, zero_mul, zero_mul, zero_mul]
    rw [h0, abs_zero]; positivity
  · push Not at hW2
    let E_ball : Set (Amb d) := Metric.closedBall x₀ T_supp
    have hEb_m : MeasurableSet E_ball := measurableSet_closedBall
    have hcongr_E : ptsDoubleOn d N N N x x Set.univ Set.univ K_sh =
        ptsDoubleOn d N N N x x E_ball Set.univ K_sh := by
      refine ptsDoubleOn_congr_sets (E₁ := Set.univ) (E₂ := Set.univ) (E₁' := E_ball) (E₂' := Set.univ)
        hd (Set.subset_univ _) subset_rfl (fun y₁ y₂ _ _ _ hK => ⟨?_, Set.mem_univ _⟩)
      by_contra hnm; apply hK
      have hgt : T_supp < ‖R • (y₁ : Amb d) - x₀‖ := by
        change ¬ (‖R • (y₁ : Amb d) - x₀‖ ≤ T_supp) at hnm; linarith
      dsimp only [K_sh]; rw [hA_supp y₁ hgt, zero_apply, inner_zero_left, mul_zero]
    rw [hcongr_E]
    let E_ball2 : Set (Amb d) := Metric.closedBall x₀ (T_supp + 2)
    have hEb2_m : MeasurableSet E_ball2 := measurableSet_closedBall
    have hcongr_E2 : ptsDoubleOn d N N N x x E_ball Set.univ K_sh =
        ptsDoubleOn d N N N x x E_ball E_ball2 K_sh := by
      refine ptsDoubleOn_congr_sets (E₁ := E_ball) (E₂ := Set.univ) (E₁' := E_ball) (E₂' := E_ball2)
        hd subset_rfl (Set.subset_univ _) (fun y₁ y₂ hy₁ _ _ hK => ⟨hy₁, ?_⟩)
      by_contra hnm; apply hK
      have h1 : ‖R • (y₁ : Amb d) - x₀‖ ≤ T_supp := by
        rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hy₁
      have h2 : T_supp + 2 < ‖R • (y₂ : Amb d) - x₀‖ := by
        have h2' : ¬ dist (R • (y₂ : Amb d)) x₀ ≤ T_supp + 2 := fun hc => hnm (Metric.mem_closedBall.mpr hc)
        rw [dist_eq_norm] at h2'; linarith only [h2']
      have htri : 2 < ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ := by
        have hna := norm_add_le (R • (y₂ : Amb d) - R • (y₁ : Amb d)) (R • (y₁ : Amb d) - x₀)
        rw [sub_add_sub_cancel, norm_sub_rev (R • (y₂ : Amb d)) (R • (y₁ : Amb d))] at hna
        linarith only [h1, h2, hna]
      dsimp only [K_sh]; rw [stressChi_zero_of_two_le htri.le, mul_zero, zero_mul, zero_mul]
    rw [hcongr_E2]
    have hbd_sh := hsh_dom hEb_m hEb2_m (M₁ := C_cnt * T_supp ^ d) (M₂ := C_cnt * T_supp ^ d)
      (V₁ := C_vol * T_supp ^ d) (M_sh := 2 * B) (K_sh := K_sh)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (fun y₁ y₂ _ _ _ => hK_sh_dom _ _)
      (fun i j hij _ _ => sep_rescaled hcfg hij)
      (fun i j hij _ _ => sep_rescaled hcfg hij)
      (fun i j hne _ _ => sep_rescaled hcfg (fun h => hne (congrArg x h)))
      (hcard_ball hTs1 (by linarith))
      (hcard_ball (by linarith) (by linarith))
      hvol_E
    have hW_pow : (1 : ℝ) ≤ (2 : ℝ) ^ a_exp * W ^ (-a_exp) := by
      have h1 : W ^ a_exp ≤ (2 : ℝ) ^ a_exp := Real.rpow_le_rpow hW_pos.le hW2.le ha_pos.le
      calc (1 : ℝ) = W ^ a_exp * W ^ (-a_exp) := by rw [← Real.rpow_add hW_pos, add_neg_cancel, Real.rpow_zero]
        _ ≤ (2 : ℝ) ^ a_exp * W ^ (-a_exp) := mul_le_mul_of_nonneg_right h1 (by positivity)
    calc |ptsDoubleOn d N N N x x E_ball E_ball2 K_sh|
        ≤ C_sh_dom * (2 * B) * (C_cnt * T_supp ^ d + C_cnt * T_supp ^ d + C_vol * T_supp ^ d) := hbd_sh
      _ = (C_sh_dom * 2 * (C_cnt + C_cnt + C_vol)) * B * T_supp ^ d * 1 := by ring
      _ ≤ (C_sh_dom * 2 * (C_cnt + C_cnt + C_vol)) * B * T_supp ^ d * ((2 : ℝ) ^ a_exp * W ^ (-a_exp)) :=
          mul_le_mul_of_nonneg_left hW_pow (by positivity)
      _ = (C_sh_dom * 2 * (C_cnt + C_cnt + C_vol) * (2 : ℝ) ^ a_exp) * B * T_supp ^ d * W ^ (-a_exp) := by ring

/-- Active-shell bivariate derivative bound helper for `stressOp_cutoff_diff_bound`. -/
private lemma stressOp_cutoff_shell_deriv {d : ℕ} {s : ℝ} (m_ord : ℕ) {C_rat C_biv C_rad : ℝ}
    (hC_rad : 1 ≤ C_rad)
    (hbiv : ∀ {r T B M_φ : ℝ} (_ : 0 < r) (_ : 0 < T) (_ : r ≤ (4 * C_rat) * T) (_ : 0 ≤ B) (_ : 0 ≤ M_φ)
      {φ : Amb d → ℝ} (_ : ContDiff ℝ ((2 * m_ord : ℕ) : ℕ) φ)
      (_ : ∀ k ≤ 2 * m_ord, ∀ w : Amb d, ‖iteratedFDeriv ℝ k φ w‖ ≤ M_φ * r ^ (-(k : ℝ)))
      {A : Amb d → (Amb d →L[ℝ] Amb d)} (_ : ContDiff ℝ ((2 * m_ord : ℕ) : ℕ) A)
      (_ : ∀ k ≤ 2 * m_ord, ∀ y : Amb d, ‖iteratedFDeriv ℝ k A y‖ ≤ B * T ^ (-(k : ℝ))),
      let H : Amb d → Amb d → ℝ := fun a b =>
        φ (a - b) * rieszShellK (s + 2) r (a - b) * ⟪A a (a - b), a - b⟫_ℝ
      ContDiff ℝ ((2 * m_ord : ℕ) : ℕ) (Function.uncurry H) ∧
      (∀ a : Amb d, H a a = 0) ∧
      (∀ a b : Amb d, 2 * r < ‖a - b‖ → H a b = 0) ∧
      (∀ k ≤ 2 * m_ord, ∀ q : Amb d × Amb d,
        ‖iteratedFDeriv ℝ k (Function.uncurry H) q‖ ≤ C_biv * M_φ * B * r ^ (-s) * r ^ (-(k : ℝ))))
    (hrad : ∀ (a : Amb d) (r : ℝ), 0 < r → ∀ j ≤ 2 * m_ord, ∀ x : Amb d,
      ‖iteratedFDeriv ℝ j (fun y => stressChi (‖y - a‖ / r)) x‖ ≤ C_rad * r ^ (-(j : ℝ)))
    {W T T' B : ℝ} (hW_pos : 0 < W) (hT_pos : 0 < T) (hT'T : T' ≤ C_rat * T) (hB : 0 ≤ B)
    {A : Amb d → (Amb d →L[ℝ] Amb d)}
    (hA_cd : ContDiff ℝ ((2 * m_ord : ℕ) : ℕ) A)
    (hA_bd : ∀ k ≤ 2 * m_ord, ∀ y : Amb d, ‖iteratedFDeriv ℝ k A y‖ ≤ B * T ^ (-(k : ℝ)))
    (k : ℕ) (hk_hi : (2 : ℝ) ^ (k + 1) < 4 * T') :
    let M_φ : ℝ := 2 * C_rad * (4 : ℝ) ^ (2 * m_ord)
    let K_shell : Amb d → Amb d → ℝ := fun a b =>
      (stressChi (‖a - b‖ / T') - stressChi (‖a - b‖ / W)) *
        rieszShellK (s + 2) ((2 : ℝ) ^ (k + 1)) (a - b) * ⟪A a (a - b), a - b⟫_ℝ
    ∃ Hk : Amb d → Amb d → ℝ,
      (∀ a b : Amb d, K_shell a b = Hk a b) ∧
      ContDiff ℝ ((2 * m_ord : ℕ) : ℕ) (Function.uncurry Hk) ∧
      (∀ a : Amb d, Hk a a = 0) ∧
      (∀ a b : Amb d, 2 * (2 : ℝ) ^ (k + 1) < ‖a - b‖ → Hk a b = 0) ∧
      (∀ l ≤ 2 * m_ord, ∀ q : Amb d × Amb d,
        ‖iteratedFDeriv ℝ l (Function.uncurry Hk) q‖ ≤
          (C_biv * M_φ * B * ((2 : ℝ) ^ (k + 1)) ^ (-s)) * ((2 : ℝ) ^ (k + 1)) ^ (-(l : ℝ))) := by
  intro M_φ K_shell
  let rk : ℝ := (2 : ℝ) ^ (k + 1)
  have hrk_pos : 0 < rk := by positivity
  have hMφ_pos : 0 < M_φ := by positivity
  have hrk_T : rk ≤ (4 * C_rat) * T := by nlinarith
  have hchi_scale : ∀ (S_sc : ℝ), rk / 4 ≤ S_sc →
      ∀ l ≤ 2 * m_ord, ∀ w : Amb d,
        ‖iteratedFDeriv ℝ l (fun v : Amb d => stressChi (‖v‖ / S_sc)) w‖ ≤
          (C_rad * (4 : ℝ) ^ (2 * m_ord)) * rk ^ (-(l : ℝ)) := fun S_sc hS l hl w => by
    have hS_pos : 0 < S_sc := by linarith
    have h1 := hrad 0 S_sc hS_pos l hl w
    have heq0 : (fun v : Amb d => stressChi (‖v - (0 : Amb d)‖ / S_sc)) = fun v => stressChi (‖v‖ / S_sc) :=
      funext fun v => by simp
    rw [heq0] at h1
    have hpow : S_sc ^ (-(l : ℝ)) ≤ (4 : ℝ) ^ (2 * m_ord) * rk ^ (-(l : ℝ)) := by
      have hle := Real.rpow_le_rpow_of_nonpos hrk_pos (show rk ≤ 4 * S_sc by linarith) (neg_nonpos.mpr (Nat.cast_nonneg l))
      rw [Real.mul_rpow (by norm_num) hS_pos.le] at hle
      have h2 : S_sc ^ (-(l : ℝ)) ≤ (4 : ℝ) ^ l * rk ^ (-(l : ℝ)) := by
        calc S_sc ^ (-(l : ℝ)) = (4 : ℝ) ^ l * ((4 : ℝ) ^ (-(l : ℝ)) * S_sc ^ (-(l : ℝ))) := by
              rw [← Real.rpow_natCast (4 : ℝ) l, ← mul_assoc, ← Real.rpow_add (by norm_num), (add_neg_cancel _), Real.rpow_zero, one_mul]
          _ ≤ (4 : ℝ) ^ l * rk ^ (-(l : ℝ)) := mul_le_mul_of_nonneg_left hle (by positivity)
      exact h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (by positivity))
    exact h1.trans ((mul_le_mul_of_nonneg_left hpow (by linarith)).trans_eq (by ring))
  have hchi_cd : ∀ (S_sc : ℝ), ContDiff ℝ ((2 * m_ord : ℕ) : ℕ) (fun v : Amb d => stressChi (‖v‖ / S_sc)) := fun S_sc => by
    have heq : (fun v : Amb d => stressChi (‖v‖ / S_sc)) = fun v => stressChi (‖v - (0 : Amb d)‖ / S_sc) := funext fun v => by simp
    rw [heq]; exact (radial_cutoff_contDiff (0 : Amb d) S_sc).of_le (WithTop.coe_le_coe.mpr (le_top : ((2 * m_ord : ℕ) : ℕ∞) ≤ ⊤))
  by_cases hrk4W : rk < 4 * W
  · let φ_k : Amb d → ℝ := fun w => stressChi (‖w‖ / T') - stressChi (‖w‖ / W)
    have hφ_cd : ContDiff ℝ ((2 * m_ord : ℕ) : ℕ) φ_k := (hchi_cd T').sub (hchi_cd W)
    have hφ_bd : ∀ l ≤ 2 * m_ord, ∀ w : Amb d, ‖iteratedFDeriv ℝ l φ_k w‖ ≤ M_φ * rk ^ (-(l : ℝ)) := fun l hl w => by
      have hT'_ge : rk / 4 ≤ T' := by linarith
      have hW_ge : rk / 4 ≤ W := by linarith
      have hsub := congr_fun (iteratedFDeriv_sub
        ((hchi_cd T').of_le (by exact_mod_cast hl))
        ((hchi_cd W).of_le (by exact_mod_cast hl))) w
      change ‖iteratedFDeriv ℝ l ((fun v : Amb d => stressChi (‖v‖ / T')) - (fun v : Amb d => stressChi (‖v‖ / W))) w‖ ≤ _
      rw [hsub]
      calc _ ≤ ‖iteratedFDeriv ℝ l (fun v : Amb d => stressChi (‖v‖ / T')) w‖ +
              ‖iteratedFDeriv ℝ l (fun v : Amb d => stressChi (‖v‖ / W)) w‖ := norm_sub_le _ _
        _ ≤ (C_rad * (4 : ℝ) ^ (2 * m_ord)) * rk ^ (-(l : ℝ)) +
              (C_rad * (4 : ℝ) ^ (2 * m_ord)) * rk ^ (-(l : ℝ)) := add_le_add (hchi_scale T' hT'_ge l hl w) (hchi_scale W hW_ge l hl w)
        _ = M_φ * rk ^ (-(l : ℝ)) := by dsimp only [M_φ]; ring
    obtain ⟨hcd, h0, hsupp, hbd⟩ := hbiv hrk_pos hT_pos hrk_T hB hMφ_pos.le hφ_cd hφ_bd hA_cd hA_bd
    exact ⟨_, fun _ _ => rfl, hcd, h0, hsupp, fun l hl q => hbd l hl q⟩
  · push Not at hrk4W
    let φ_k : Amb d → ℝ := fun w => stressChi (‖w‖ / T')
    have hφ_cd : ContDiff ℝ ((2 * m_ord : ℕ) : ℕ) φ_k := hchi_cd T'
    have hφ_bd : ∀ l ≤ 2 * m_ord, ∀ w : Amb d, ‖iteratedFDeriv ℝ l φ_k w‖ ≤ M_φ * rk ^ (-(l : ℝ)) := fun l hl w =>
      (hchi_scale T' (by linarith) l hl w).trans (mul_le_mul_of_nonneg_right (by dsimp only [M_φ]; linarith [show 0 ≤ C_rad * (4 : ℝ) ^ (2 * m_ord) by positivity]) (by positivity))
    obtain ⟨hcd, h0, hsupp, hbd⟩ := hbiv hrk_pos hT_pos hrk_T hB hMφ_pos.le hφ_cd hφ_bd hA_cd hA_bd
    refine ⟨_, fun a b => ?_, hcd, h0, hsupp, fun l hl q => hbd l hl q⟩
    by_cases hd : ‖a - b‖ ≤ rk / 2
    · dsimp only [K_shell]; rw [rieszShellK_supp hrk_pos (Or.inl hd)]; ring
    · push Not at hd
      have h0W : stressChi (‖a - b‖ / W) = 0 := stressChi_zero_of_two_le (by rw [le_div_iff₀ hW_pos]; linarith)
      dsimp only [K_shell, φ_k]; rw [h0W, sub_zero]

/-- Dyadic telescoping decomposition of `stressOp s T' A - stressOp s W A` into short-range plus dyadic shells. -/
private lemma stressOp_cutoff_diff_decomp {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {x : Fin N → S d} {s W T' B : ℝ} (hsd : s < (d : ℝ))
    (hW_pos : 0 < W) (hWT' : W ≤ T') (hB : 0 ≤ B)
    {A : Amb d → (Amb d →L[ℝ] Amb d)} (hA_cont : Continuous A) (hA_norm : ∀ y : Amb d, ‖A y‖ ≤ B) :
    let K_dy : ℕ := Nat.clog 2 (Nat.ceil (2 * T')) + 1
    let K_sh : Amb d → Amb d → ℝ := fun a b =>
      (stressChi (‖a - b‖ / T') - stressChi (‖a - b‖ / W)) * stressChi ‖a - b‖ *
        ‖a - b‖ ^ (-s - 2) * ⟪A a (a - b), a - b⟫_ℝ
    let K_shell : ℕ → Amb d → Amb d → ℝ := fun k a b =>
      (stressChi (‖a - b‖ / T') - stressChi (‖a - b‖ / W)) *
        rieszShellK (s + 2) ((2 : ℝ) ^ (k + 1)) (a - b) * ⟪A a (a - b), a - b⟫_ℝ
    stressOp d N x s T' A - stressOp d N x s W A =
      ptsDoubleOn d N N N x x Set.univ Set.univ K_sh +
      ∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x Set.univ Set.univ (K_shell k) := by
  intro K_dy K_sh K_shell
  have hT'_pos : 0 < T' := by linarith
  have hA_meas : Measurable A := hA_cont.measurable
  have hi_T' := integrable_riesz_prod_sigma (N := N) hd hN hsd MeasurableSet.univ MeasurableSet.univ
    (stressKernel_measurable s T' hA_meas) hB (stressKernel_abs_le hB hA_norm)
  have hi_W := integrable_riesz_prod_sigma (N := N) hd hN hsd MeasurableSet.univ MeasurableSet.univ
    (stressKernel_measurable s W hA_meas) hB (stressKernel_abs_le hB hA_norm)
  dsimp only at hi_T' hi_W
  rw [stressOp_eq_ptsDoubleOn, stressOp_eq_ptsDoubleOn,
    ← ptsDoubleOn_sub (fun i => hi_T'.1 (x i)) (fun i => hi_W.1 (x i))
      (fun j => hi_T'.2.1 (x j)) (fun j => hi_W.2.1 (x j)) hi_T'.2.2 hi_W.2.2]
  have h2K_ge : 2 * T' ≤ (2 : ℝ) ^ K_dy := by
    have h1 : Nat.ceil (2 * T') ≤ 2 ^ (Nat.clog 2 (Nat.ceil (2 * T'))) := Nat.le_pow_clog (by norm_num) _
    have h2 : (2 * T' : ℝ) ≤ ((2 ^ (Nat.clog 2 (Nat.ceil (2 * T'))) : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast h1)
    exact h2.trans (by dsimp only [K_dy]; push_cast; exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
  have hK_sh_meas : Measurable (Function.uncurry K_sh) := by
    have hm1 := (stressKernel_measurable s T' hA_meas).sub (stressKernel_measurable s W hA_meas)
    have hchi : Measurable (fun p : Amb d × Amb d => stressChi ‖p.1 - p.2‖) :=
      stressChi_contDiff.continuous.measurable.comp (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable
    have hfeq : Function.uncurry K_sh =
        (Function.uncurry (stressKernel s T' A) - Function.uncurry (stressKernel s W A)) *
        (fun p : Amb d × Amb d => stressChi ‖p.1 - p.2‖) := funext fun p => by
      dsimp only [Function.uncurry, K_sh, stressKernel, Pi.sub_apply, Pi.mul_apply]; ring
    rw [hfeq]; exact hm1.mul hchi
  have hK_sh_dom : ∀ a b : Amb d, |K_sh a b| ≤ (2 * B) * shortRieszK s (a - b) := fun a b => by
    by_cases hab : a = b
    · subst hab
      simp only [K_sh, shortRieszK, sub_self, norm_zero, ContinuousLinearMap.map_zero,
        inner_zero_left, mul_zero, abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (stressChi_nonneg _) (Real.rpow_nonneg le_rfl _))
    · have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
      have hcd : |stressChi (‖a - b‖ / T') - stressChi (‖a - b‖ / W)| ≤ 2 := by
        have h1 := stressChi_nonneg (‖a - b‖ / T'); have h2 := stressChi_le_one (‖a - b‖ / T')
        have h3 := stressChi_nonneg (‖a - b‖ / W); have h4 := stressChi_le_one (‖a - b‖ / W)
        rw [abs_le]; constructor <;> linarith
      have hinn : |⟪A a (a - b), a - b⟫_ℝ| ≤ B * ‖a - b‖ ^ 2 := by
        calc |⟪A a (a - b), a - b⟫_ℝ| ≤ ‖A a (a - b)‖ * ‖a - b‖ := abs_real_inner_le_norm _ _
          _ ≤ (B * ‖a - b‖) * ‖a - b‖ := mul_le_mul_of_nonneg_right
              (((A a).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA_norm a) (norm_nonneg _))) (norm_nonneg _)
          _ = B * ‖a - b‖ ^ 2 := by ring
      have hpow : ‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ 2 = ‖a - b‖ ^ (-s) := by
        rw [← Real.rpow_natCast ‖a - b‖ 2, ← Real.rpow_add hpos]; congr 1; push_cast; ring
      dsimp only [K_sh, shortRieszK]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (stressChi_nonneg _),
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (a - b)) (-s - 2))]
      calc |stressChi (‖a - b‖ / T') - stressChi (‖a - b‖ / W)| * stressChi ‖a - b‖ *
              ‖a - b‖ ^ (-s - 2) * |⟪A a (a - b), a - b⟫_ℝ|
          ≤ 2 * stressChi ‖a - b‖ * ‖a - b‖ ^ (-s - 2) * (B * ‖a - b‖ ^ 2) := by
            have h1 := mul_le_mul_of_nonneg_right hcd (stressChi_nonneg ‖a - b‖)
            have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg (a - b)) (-s - 2))
            have hnn : 0 ≤ 2 * stressChi ‖a - b‖ * ‖a - b‖ ^ (-s - 2) :=
              mul_nonneg (mul_nonneg (by norm_num) (stressChi_nonneg _)) (Real.rpow_nonneg (norm_nonneg (a - b)) (-s - 2))
            exact mul_le_mul h2 hinn (abs_nonneg _) hnn
        _ = (2 * B) * (stressChi ‖a - b‖ * (‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ 2)) := by ring
        _ = (2 * B) * (stressChi ‖a - b‖ * ‖a - b‖ ^ (-s)) := by rw [hpow]
  have hK_shell_cont : ∀ k : ℕ, Continuous (Function.uncurry (K_shell k)) := fun k => by
    have hsub : Continuous (fun p : Amb d × Amb d => p.1 - p.2) := continuous_fst.sub continuous_snd
    have hc1 : Continuous (fun p : Amb d × Amb d => stressChi (‖p.1 - p.2‖ / T') - stressChi (‖p.1 - p.2‖ / W)) :=
      (stressChi_contDiff.continuous.comp (hsub.norm.div_const T')).sub
        (stressChi_contDiff.continuous.comp (hsub.norm.div_const W))
    have hc2 : Continuous (fun p : Amb d × Amb d => rieszShellK (s + 2) ((2 : ℝ) ^ (k + 1)) (p.1 - p.2)) :=
      (rieszShellK_contDiff (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1))).continuous.comp hsub
    have hc3 : Continuous (fun p : Amb d × Amb d => ⟪A p.1 (p.1 - p.2), p.1 - p.2⟫_ℝ) :=
      ((isBoundedBilinearMap_apply.continuous).comp ((hA_cont.comp continuous_fst).prodMk hsub)).inner hsub
    exact (hc1.mul hc2).mul hc3
  have hsplit_ker : ∀ a b : Amb d,
      stressKernel s T' A a b - stressKernel s W A a b =
        K_sh a b + ∑ k ∈ Finset.range K_dy, K_shell k a b := fun a b => by
    by_cases h2T : 2 * T' < ‖a - b‖
    · have h0T' : stressChi (‖a - b‖ / T') = 0 := stressChi_zero_of_two_le (by rw [le_div_iff₀ hT'_pos]; linarith)
      have h0W : stressChi (‖a - b‖ / W) = 0 := stressChi_zero_of_two_le (by rw [le_div_iff₀ hW_pos]; linarith)
      simp [stressKernel, K_sh, K_shell, h0T', h0W]
    · push Not at h2T
      have htel := shellBump_telescoping ‖a - b‖ K_dy
      have h1K : stressChi (‖a - b‖ / (2 : ℝ) ^ K_dy) = 1 :=
        stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr (h2T.trans h2K_ge))
      rw [h1K] at htel
      have hsum_eq : (∑ k ∈ Finset.range K_dy, K_shell k a b) =
          (stressChi (‖a - b‖ / T') - stressChi (‖a - b‖ / W)) *
            (∑ k ∈ Finset.range K_dy, shellBump (‖a - b‖ / (2 : ℝ) ^ (k + 1))) *
            ‖a - b‖ ^ (-s - 2) * ⟪A a (a - b), a - b⟫_ℝ := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by dsimp only [K_shell, rieszShellK]; ring
      rw [hsum_eq]
      dsimp only [stressKernel, K_sh]
      have hfac : (stressChi (‖a - b‖ / T') - stressChi (‖a - b‖ / W)) * stressChi ‖a - b‖ *
            ‖a - b‖ ^ (-s - 2) * ⟪A a (a - b), a - b⟫_ℝ +
          (stressChi (‖a - b‖ / T') - stressChi (‖a - b‖ / W)) *
            (∑ k ∈ Finset.range K_dy, shellBump (‖a - b‖ / (2 : ℝ) ^ (k + 1))) *
            ‖a - b‖ ^ (-s - 2) * ⟪A a (a - b), a - b⟫_ℝ =
          (stressChi (‖a - b‖ / T') - stressChi (‖a - b‖ / W)) *
            (stressChi ‖a - b‖ + ∑ k ∈ Finset.range K_dy, shellBump (‖a - b‖ / (2 : ℝ) ^ (k + 1))) *
            ‖a - b‖ ^ (-s - 2) * ⟪A a (a - b), a - b⟫_ℝ := by ring
      rw [hfac, ← htel]; ring
  have hsum_cd : Continuous (Function.uncurry fun a b => ∑ k ∈ Finset.range K_dy, K_shell k a b) := by
    have heq : (Function.uncurry fun a b => ∑ k ∈ Finset.range K_dy, K_shell k a b) =
        fun p => ∑ k ∈ Finset.range K_dy, Function.uncurry (K_shell k) p := by ext p; rfl
    rw [heq]; exact continuous_finsetSum _ fun k _ => hK_shell_cont k
  have hi_sh := integrable_riesz_prod_sigma (N := N) (K := K_sh) (M := 2 * B) hd hN hsd
    MeasurableSet.univ MeasurableSet.univ hK_sh_meas (by positivity) (fun a b => (hK_sh_dom a b).trans
      (mul_le_mul_of_nonneg_left (shortRieszK_le s (a - b)) (by positivity)))
  have hi_sum := integrable_cont_prod_sigma (N := N) (K := fun a b => ∑ k ∈ Finset.range K_dy, K_shell k a b)
    MeasurableSet.univ MeasurableSet.univ hsum_cd
  dsimp only at hi_sh hi_sum
  rw [ptsDoubleOn_congr (K₂ := fun a b => K_sh a b + ∑ k ∈ Finset.range K_dy, K_shell k a b)
      (fun y₁ y₂ _ _ _ => hsplit_ker _ _) hd,
    ptsDoubleOn_add (K₁ := K_sh) (K₂ := fun a b => ∑ k ∈ Finset.range K_dy, K_shell k a b)
      (fun i => hi_sh.1 (x i)) (fun i => hi_sum.1 (x i))
      (fun j => hi_sh.2.1 (x j)) (fun j => hi_sum.2.1 (x j)) hi_sh.2.2 hi_sum.2.2,
    ptsDoubleOn_finset_sum_cont MeasurableSet.univ MeasurableSet.univ (Finset.range K_dy) K_shell
      (fun k _ => hK_shell_cont k)]

/-- Geometric sum bound for dyadic scales `W / 2 ≤ 2 ^ (k + 1)` with exponent `-a_exp < 0`. -/
private lemma dyadic_neg_rpow_sum_le {a_exp W : ℝ} (ha_pos : 0 < a_exp) (hW_pos : 0 < W)
    (K_dy : ℕ) (F : Finset ℕ) (hF_sub : F ⊆ Finset.range K_dy)
    (hF_lo : ∀ k ∈ F, W / 2 ≤ (2 : ℝ) ^ (k + 1)) :
    ∑ k ∈ F, ((2 : ℝ) ^ (k + 1)) ^ (-a_exp) ≤
      (2 : ℝ) ^ a_exp * (1 - (2 : ℝ) ^ (-a_exp))⁻¹ * W ^ (-a_exp) := by
  have h2neg_lt : (2 : ℝ) ^ (-a_exp) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  by_cases hne : F.Nonempty
  · let k0 : ℕ := F.min' hne
    have hk0_lo : W / 2 ≤ (2 : ℝ) ^ (k0 + 1) := hF_lo k0 (Finset.min'_mem F hne)
    let q_g : ℝ := (2 : ℝ) ^ (-a_exp)
    have hqg_pos : 0 < q_g := by positivity
    have hqg_lt1 : q_g < 1 := h2neg_lt
    have hsub_ico : F ⊆ (Finset.range K_dy).image (· + k0) := fun k hk => by
      have hk_lt : k < K_dy := Finset.mem_range.mp (hF_sub hk)
      have hk_ge : k0 ≤ k := Finset.min'_le F k hk
      exact Finset.mem_image.mpr ⟨k - k0, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel hk_ge⟩
    have hsum_le : ∑ k ∈ F, ((2 : ℝ) ^ (k + 1)) ^ (-a_exp) ≤
        ∑ j ∈ Finset.range K_dy, ((2 : ℝ) ^ (j + k0 + 1)) ^ (-a_exp) := by
      calc ∑ k ∈ F, ((2 : ℝ) ^ (k + 1)) ^ (-a_exp)
          ≤ ∑ k ∈ (Finset.range K_dy).image (· + k0), ((2 : ℝ) ^ (k + 1)) ^ (-a_exp) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun _ _ _ => by positivity
        _ = ∑ j ∈ Finset.range K_dy, ((2 : ℝ) ^ (j + k0 + 1)) ^ (-a_exp) :=
            Finset.sum_image fun a _ b _ h => Nat.add_right_cancel h
    have hterm_eq : ∀ j : ℕ, ((2 : ℝ) ^ (j + k0 + 1)) ^ (-a_exp) = ((2 : ℝ) ^ (k0 + 1)) ^ (-a_exp) * q_g ^ j := fun j => by
      rw [show j + k0 + 1 = j + (k0 + 1) by omega, pow_add, Real.mul_rpow (by positivity) (by positivity), mul_comm,
        ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
        mul_comm (j : ℝ) (-a_exp), Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hgeom_le : ∑ j ∈ Finset.range K_dy, q_g ^ j ≤ (1 - q_g)⁻¹ := by
      rw [geom_sum_eq hqg_lt1.ne, show (q_g ^ K_dy - 1) / (q_g - 1) = (1 - q_g ^ K_dy) / (1 - q_g) by
        field_simp [sub_ne_zero.mpr hqg_lt1.ne, sub_ne_zero.mpr hqg_lt1.ne']; ring,
        div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right (by linarith only [pow_nonneg hqg_pos.le K_dy])
        (inv_nonneg.mpr (by linarith only [hqg_lt1]))).trans_eq (one_mul _)
    have hk0_pow : ((2 : ℝ) ^ (k0 + 1)) ^ (-a_exp) ≤ (2 : ℝ) ^ a_exp * W ^ (-a_exp) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (1 / 2) * W)
        (by linarith only [hk0_lo] : (1 / 2) * W ≤ (2 : ℝ) ^ (k0 + 1)) (by linarith only [ha_pos] : -a_exp ≤ 0)
      rw [Real.mul_rpow (by norm_num) hW_pos.le,
        show ((1 / 2 : ℝ) ^ (-a_exp)) = (2 : ℝ) ^ a_exp by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]] at h1
      exact h1
    calc ∑ k ∈ F, ((2 : ℝ) ^ (k + 1)) ^ (-a_exp)
        ≤ ∑ j ∈ Finset.range K_dy, (((2 : ℝ) ^ (k0 + 1)) ^ (-a_exp) * q_g ^ j) := by
          simpa only [hterm_eq] using hsum_le
      _ = ((2 : ℝ) ^ (k0 + 1)) ^ (-a_exp) * ∑ j ∈ Finset.range K_dy, q_g ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ a_exp * W ^ (-a_exp)) * (1 - q_g)⁻¹ :=
          mul_le_mul hk0_pow hgeom_le (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (2 : ℝ) ^ a_exp * (1 - (2 : ℝ) ^ (-a_exp))⁻¹ * W ^ (-a_exp) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have : 0 < (1 - (2 : ℝ) ^ (-a_exp))⁻¹ := inv_pos.mpr (by linarith)
    positivity

/-- Cardinality bound (`≤ 5`) for big dyadic shells satisfying `3 * R < 8 * 2^(k+1)` and `2^(k+1) < 12 * R`. -/
private lemma dyadic_big_shells_card_le_five {R : ℝ} (F : Finset ℕ)
    (hlo : ∀ k ∈ F, 3 * R < 8 * (2 : ℝ) ^ (k + 1))
    (hhi : ∀ k ∈ F, (2 : ℝ) ^ (k + 1) < 12 * R) :
    F.card ≤ 5 := by
  by_cases hne : F.Nonempty
  · let k0 : ℕ := F.min' hne
    have hk0_gt : 3 * R < 8 * (2 : ℝ) ^ (k0 + 1) := hlo k0 (Finset.min'_mem F hne)
    have hsub_ico : F ⊆ Finset.Ico k0 (k0 + 5) := fun k hk => by
      have hge : k0 ≤ k := Finset.min'_le F k hk
      have hlt_12 : (2 : ℝ) ^ (k + 1) < 12 * R := hhi k hk
      have hlt_pow : (2 : ℝ) ^ (k + 1) < (2 : ℝ) ^ (k0 + 1 + 5) := by
        conv_rhs => rw [pow_add, show (2 : ℝ) ^ 5 = 32 by norm_num]
        linarith only [hlt_12, hk0_gt]
      have hk_lt : k < k0 + 5 := by
        by_contra hge5; push Not at hge5
        have hle_p : (2 : ℝ) ^ (k0 + 1 + 5) ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith only [hlt_pow, hle_p]
      exact Finset.mem_Ico.mpr ⟨hge, hk_lt⟩
    exact (Finset.card_le_card hsub_ico).trans (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Pure algebraic reduction for a small dyadic shell in `stressOp_cutoff_diff_bound`. -/
private lemma stressOp_small_shell_alg {d : ℕ} {s p T' T_supp R rk B C_sh_s C_sc C_biv M_φ C_m val : ℝ}
    (hC_sh_s : 0 ≤ C_sh_s) (hC_sc : 0 ≤ C_sc) (hC_biv : 0 ≤ C_biv) (hMφ : 0 ≤ M_φ)
    (hB : 0 ≤ B) (hTs_pos : 0 < T_supp) (hrk_pos : 0 < rk) (hcg_pos : 0 < Part4bGeomOps.c_geom d)
    (hT'3R : T' ≤ 3 * R) (hk_hi : rk < 4 * T')
    (hCm_ge4 : 4 ≤ C_m) (hCm_ge48 : 48 / Part4bGeomOps.c_geom d ≤ C_m)
    (hbranch : (T' ≤ (3 / 32) * R ∧ T' ≤ T_supp) ∨ (Part4bGeomOps.c_geom d / 4) * R ≤ T_supp)
    (h1 : val ≤ C_sh_s * C_sc * C_sc * (C_biv * M_φ * B * rk ^ (-s)) *
      (max 1 (T_supp / rk)) ^ d * rk ^ (2 * ((d : ℝ) - p))) :
    val ≤ (C_sh_s * C_sc * C_sc * (C_biv * M_φ) * C_m ^ d) * B * T_supp ^ d *
      rk ^ (-(2 * p - ((d : ℝ) - s))) := by
  have hrat_le : max 1 (T_supp / rk) ≤ C_m * (T_supp / rk) := by
    refine max_le ?_ (le_mul_of_one_le_left (by positivity) (by linarith only [hCm_ge4]))
    rw [← mul_div_assoc, one_le_div hrk_pos]
    rcases hbranch with ⟨_, hT'Ts⟩ | hcgTs
    · calc rk ≤ 4 * T' := hk_hi.le
        _ ≤ 4 * T_supp := by linarith only [hT'Ts]
        _ ≤ C_m * T_supp := mul_le_mul_of_nonneg_right hCm_ge4 hTs_pos.le
    · have h12R : 12 * R ≤ (48 / Part4bGeomOps.c_geom d) * T_supp := by
        have hmul : (Part4bGeomOps.c_geom d / 4) * (48 / Part4bGeomOps.c_geom d) = 12 := by
          field_simp [hcg_pos.ne']; ring
        calc 12 * R = (48 / Part4bGeomOps.c_geom d) * ((Part4bGeomOps.c_geom d / 4) * R) := by
              rw [← mul_assoc, mul_comm (48 / _), hmul]
          _ ≤ (48 / Part4bGeomOps.c_geom d) * T_supp := mul_le_mul_of_nonneg_left hcgTs (by positivity)
      calc rk ≤ 4 * T' := hk_hi.le
        _ ≤ 12 * R := by linarith only [hT'3R]
        _ ≤ (48 / Part4bGeomOps.c_geom d) * T_supp := h12R
        _ ≤ C_m * T_supp := mul_le_mul_of_nonneg_right hCm_ge48 hTs_pos.le
  have hpow_m : (max 1 (T_supp / rk)) ^ d ≤ C_m ^ d * (T_supp ^ d * rk ^ (-(d : ℝ))) := by
    calc (max 1 (T_supp / rk)) ^ d ≤ (C_m * (T_supp / rk)) ^ d :=
          pow_le_pow_left₀ (by positivity) hrat_le d
      _ = C_m ^ d * (T_supp ^ d * (rk ^ d)⁻¹) := by rw [mul_pow, div_pow, div_eq_mul_inv]
      _ = C_m ^ d * (T_supp ^ d * rk ^ (-(d : ℝ))) := by
          rw [← Real.rpow_natCast rk d, Real.rpow_neg hrk_pos.le]
  have hexp : rk ^ (-s) * (rk ^ (-(d : ℝ)) * rk ^ (2 * ((d : ℝ) - p))) =
      rk ^ (-(2 * p - ((d : ℝ) - s))) := by
    rw [← Real.rpow_add hrk_pos, ← Real.rpow_add hrk_pos]; congr 1; ring
  refine h1.trans ?_
  calc C_sh_s * C_sc * C_sc * (C_biv * M_φ * B * rk ^ (-s)) * (max 1 (T_supp / rk)) ^ d * rk ^ (2 * ((d : ℝ) - p))
      ≤ C_sh_s * C_sc * C_sc * (C_biv * M_φ * B * rk ^ (-s)) * (C_m ^ d * (T_supp ^ d * rk ^ (-(d : ℝ)))) * rk ^ (2 * ((d : ℝ) - p)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_m (by positivity)) (by positivity)
    _ = (C_sh_s * C_sc * C_sc * (C_biv * M_φ) * C_m ^ d) * B * T_supp ^ d *
          (rk ^ (-s) * (rk ^ (-(d : ℝ)) * rk ^ (2 * ((d : ℝ) - p)))) := by ring
    _ = (C_sh_s * C_sc * C_sc * (C_biv * M_φ) * C_m ^ d) * B * T_supp ^ d * rk ^ (-(2 * p - ((d : ℝ) - s))) := by
        rw [hexp]

/-- Pure algebraic reduction for a big dyadic shell in `stressOp_cutoff_diff_bound`. -/
private lemma stressOp_big_shell_alg {d : ℕ} {s a_exp W T' T_supp R B C_big_one C_sc C_biv M_φ val : ℝ}
    (ha_pos : 0 < a_exp) (hW_pos : 0 < W) (hWT' : W ≤ T') (hT'3R : T' ≤ 3 * R)
    (hR_pos : 0 < R) (hcg_pos : 0 < Part4bGeomOps.c_geom d)
    (hcgTs : (Part4bGeomOps.c_geom d / 4) * R ≤ T_supp)
    (hC_big_one : 0 ≤ C_big_one) (hC_sc : 0 ≤ C_sc) (hC_biv : 0 ≤ C_biv) (hMφ : 0 ≤ M_φ) (hB : 0 ≤ B)
    (h1 : val ≤ C_big_one * (8 / 3 : ℝ) ^ s * C_sc * C_sc * (C_biv * M_φ * B) * R ^ ((d : ℝ) - a_exp)) :
    val ≤ (C_big_one * (8 / 3 : ℝ) ^ s * C_sc * C_sc * (C_biv * M_φ) *
      (4 / Part4bGeomOps.c_geom d) ^ d * (3 : ℝ) ^ a_exp) * B * T_supp ^ d * W ^ (-a_exp) := by
  have hR_to_Ts : R ^ ((d : ℝ) - a_exp) ≤ (4 / Part4bGeomOps.c_geom d) ^ d * (3 : ℝ) ^ a_exp * T_supp ^ d * W ^ (-a_exp) := by
    have hTs_nn : 0 ≤ T_supp := by nlinarith only [hcgTs, hR_pos, hcg_pos]
    have hR_le : R ≤ (4 / Part4bGeomOps.c_geom d) * T_supp := by
      have hmul : (4 / Part4bGeomOps.c_geom d) * (Part4bGeomOps.c_geom d / 4) = 1 := by field_simp [hcg_pos.ne']
      calc R = (4 / Part4bGeomOps.c_geom d) * ((Part4bGeomOps.c_geom d / 4) * R) := by rw [← mul_assoc, hmul, one_mul]
        _ ≤ (4 / Part4bGeomOps.c_geom d) * T_supp := mul_le_mul_of_nonneg_left hcgTs (by positivity)
    have hRd : R ^ (d : ℝ) ≤ (4 / Part4bGeomOps.c_geom d) ^ d * T_supp ^ d := by
      rw [Real.rpow_natCast, ← mul_pow]; exact pow_le_pow_left₀ hR_pos.le hR_le d
    have hRa : R ^ (-a_exp) ≤ (3 : ℝ) ^ a_exp * W ^ (-a_exp) := by
      have hle := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (1 / 3) * W)
        (by linarith only [hWT', hT'3R] : (1 / 3) * W ≤ R) (by linarith only [ha_pos] : -a_exp ≤ 0)
      rw [Real.mul_rpow (by norm_num) hW_pos.le,
        show ((1 / 3 : ℝ) ^ (-a_exp)) = (3 : ℝ) ^ a_exp by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]] at hle
      exact hle
    rw [sub_eq_add_neg, Real.rpow_add hR_pos]
    calc R ^ (d : ℝ) * R ^ (-a_exp)
        ≤ ((4 / Part4bGeomOps.c_geom d) ^ d * T_supp ^ d) * ((3 : ℝ) ^ a_exp * W ^ (-a_exp)) :=
          mul_le_mul hRd hRa (by positivity) (by positivity)
      _ = (4 / Part4bGeomOps.c_geom d) ^ d * (3 : ℝ) ^ a_exp * T_supp ^ d * W ^ (-a_exp) := by ring
  calc val ≤ C_big_one * (8 / 3 : ℝ) ^ s * C_sc * C_sc * (C_biv * M_φ * B) * R ^ ((d : ℝ) - a_exp) := h1
    _ ≤ C_big_one * (8 / 3 : ℝ) ^ s * C_sc * C_sc * (C_biv * M_φ * B) *
          ((4 / Part4bGeomOps.c_geom d) ^ d * (3 : ℝ) ^ a_exp * T_supp ^ d * W ^ (-a_exp)) :=
        mul_le_mul_of_nonneg_left hR_to_Ts (by positivity)
    _ = (C_big_one * (8 / 3 : ℝ) ^ s * C_sc * C_sc * (C_biv * M_φ) *
          (4 / Part4bGeomOps.c_geom d) ^ d * (3 : ℝ) ^ a_exp) * B * T_supp ^ d * W ^ (-a_exp) := by ring

/-- Pure real sum splitter over small and big dyadic shells in `Finset.range K_dy`. -/
private lemma dyadic_split_sum_bound {K_dy : ℕ} {W T' R a_exp M_small M_big : ℝ}
    (ha_pos : 0 < a_exp) (hW_pos : 0 < W) (hT'3R : T' ≤ 3 * R)
    (hMs : 0 ≤ M_small) (hMb : 0 ≤ M_big)
    (f : ℕ → ℝ)
    (hzero_lo : ∀ k : ℕ, (2 : ℝ) ^ (k + 1) < W / 2 → f k = 0)
    (hzero_hi : ∀ k : ℕ, 4 * T' ≤ (2 : ℝ) ^ (k + 1) → f k = 0)
    (hsmall : ∀ k : ℕ, W / 2 ≤ (2 : ℝ) ^ (k + 1) → (2 : ℝ) ^ (k + 1) < 4 * T' →
      8 * (2 : ℝ) ^ (k + 1) ≤ 3 * R → |f k| ≤ M_small * ((2 : ℝ) ^ (k + 1)) ^ (-a_exp))
    (hbig : ∀ k : ℕ, W / 2 ≤ (2 : ℝ) ^ (k + 1) → (2 : ℝ) ^ (k + 1) < 4 * T' →
      3 * R < 8 * (2 : ℝ) ^ (k + 1) → |f k| ≤ M_big * W ^ (-a_exp)) :
    |∑ k ∈ Finset.range K_dy, f k| ≤
      (M_small * (2 : ℝ) ^ a_exp * (1 - (2 : ℝ) ^ (-a_exp))⁻¹ + 5 * M_big) * W ^ (-a_exp) := by
  let F_small : Finset ℕ := (Finset.range K_dy).filter
    (fun k => W / 2 ≤ (2 : ℝ) ^ (k + 1) ∧ (2 : ℝ) ^ (k + 1) < 4 * T' ∧ 8 * (2 : ℝ) ^ (k + 1) ≤ 3 * R)
  let F_big : Finset ℕ := (Finset.range K_dy).filter
    (fun k => W / 2 ≤ (2 : ℝ) ^ (k + 1) ∧ (2 : ℝ) ^ (k + 1) < 4 * T' ∧ 3 * R < 8 * (2 : ℝ) ^ (k + 1))
  have hdisj : Disjoint F_small F_big :=
    Finset.disjoint_filter.mpr fun k _ h1 h2 => by linarith only [h1.2.2, h2.2.2]
  have hsum_eq : ∑ k ∈ Finset.range K_dy, |f k| = ∑ k ∈ F_small ∪ F_big, |f k| := by
    refine (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_).symm
    intro k hk hnot
    by_contra hne
    have hlo : W / 2 ≤ (2 : ℝ) ^ (k + 1) := by
      by_contra hlt; push Not at hlt; exact hne (by rw [hzero_lo k hlt, abs_zero])
    have hhi : (2 : ℝ) ^ (k + 1) < 4 * T' := by
      by_contra hge; push Not at hge; exact hne (by rw [hzero_hi k hge, abs_zero])
    apply hnot; rw [Finset.mem_union]
    rcases le_or_gt (8 * (2 : ℝ) ^ (k + 1)) (3 * R) with hle | hgt
    · exact Or.inl (Finset.mem_filter.mpr ⟨hk, hlo, hhi, hle⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hk, hlo, hhi, hgt⟩)
  have hsmall_tot : ∑ k ∈ F_small, |f k| ≤ M_small * (2 : ℝ) ^ a_exp * (1 - (2 : ℝ) ^ (-a_exp))⁻¹ * W ^ (-a_exp) := by
    have hgeo := dyadic_neg_rpow_sum_le ha_pos hW_pos K_dy F_small (Finset.filter_subset _ _)
      (fun k hk => (Finset.mem_filter.mp hk).2.1)
    calc ∑ k ∈ F_small, |f k|
        ≤ ∑ k ∈ F_small, (M_small * ((2 : ℝ) ^ (k + 1)) ^ (-a_exp)) :=
          Finset.sum_le_sum fun k hk => by
            have hm := (Finset.mem_filter.mp hk).2; exact hsmall k hm.1 hm.2.1 hm.2.2
      _ = M_small * ∑ k ∈ F_small, ((2 : ℝ) ^ (k + 1)) ^ (-a_exp) := (Finset.mul_sum _ _ _).symm
      _ ≤ M_small * ((2 : ℝ) ^ a_exp * (1 - (2 : ℝ) ^ (-a_exp))⁻¹ * W ^ (-a_exp)) :=
          mul_le_mul_of_nonneg_left hgeo hMs
      _ = M_small * (2 : ℝ) ^ a_exp * (1 - (2 : ℝ) ^ (-a_exp))⁻¹ * W ^ (-a_exp) := by ring
  have hbig_tot : ∑ k ∈ F_big, |f k| ≤ 5 * M_big * W ^ (-a_exp) := by
    have hcard_big : F_big.card ≤ 5 :=
      dyadic_big_shells_card_le_five F_big (fun k hk => (Finset.mem_filter.mp hk).2.2.2)
        (fun k hk => by linarith only [(Finset.mem_filter.mp hk).2.2.1, hT'3R])
    calc ∑ k ∈ F_big, |f k|
        ≤ ∑ _k ∈ F_big, (M_big * W ^ (-a_exp)) :=
          Finset.sum_le_sum fun k hk => by
            have hm := (Finset.mem_filter.mp hk).2; exact hbig k hm.1 hm.2.1 hm.2.2
      _ = (F_big.card : ℝ) * (M_big * W ^ (-a_exp)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 5 * (M_big * W ^ (-a_exp)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_big) (mul_nonneg hMb (Real.rpow_nonneg hW_pos.le _))
      _ = 5 * M_big * W ^ (-a_exp) := by ring
  calc |∑ k ∈ Finset.range K_dy, f k|
      ≤ ∑ k ∈ Finset.range K_dy, |f k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ F_small, |f k| + ∑ k ∈ F_big, |f k| := by rw [hsum_eq, Finset.sum_union hdisj]
    _ ≤ M_small * (2 : ℝ) ^ a_exp * (1 - (2 : ℝ) ^ (-a_exp))⁻¹ * W ^ (-a_exp) + 5 * M_big * W ^ (-a_exp) :=
        (add_le_add hsmall_tot hbig_tot)
    _ = (M_small * (2 : ℝ) ^ a_exp * (1 - (2 : ℝ) ^ (-a_exp))⁻¹ + 5 * M_big) * W ^ (-a_exp) := by ring

private lemma ptsDoubleOn_zero_kernel {d N n₁ n₂ : ℕ} {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
    {E₁ E₂ : Set (Amb d)} :
    ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun _ _ => 0) = 0 := by
  simp [ptsDoubleOn]

/-- Cutoff shell difference bound for the stress operator:
`|S_{T'}(A) - S_W(A)| ≤ C * B * T_supp ^ d * W ^ (-a_exp)` for `1 ≤ W ≤ T' ≤ 3 * R`,
under either `T' ≤ (3 / 32) * R ∧ T' ≤ T_supp` or `(c_geom d / 4) * R ≤ T_supp`. -/
theorem stressOp_cutoff_diff_bound {d : ℕ} (hd : 2 ≤ d) {s p : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    (m_ord : ℕ) {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc)
    (C_rat : ℝ) (hC_rat : 1 ≤ C_rat) :
    ∃ C_cut : ℝ, 0 < C_cut ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {x₀ : Amb d} (_ : ‖x₀‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {W T T' T_supp B : ℝ}
        (_ : 1 ≤ W) (_ : W ≤ T') (_ : T' ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (_ : 1 ≤ T) (_ : T' ≤ C_rat * T)
        (_ : 1 ≤ T_supp) (_ : T_supp ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (_ : W ≤ T_supp) (_ : 0 ≤ B)
        (_ : (T' ≤ (3 / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ∧ T' ≤ T_supp) ∨
             (Part4bGeomOps.c_geom d / 4) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ T_supp)
        {A : Amb d → (Amb d →L[ℝ] Amb d)}
        (_ : ContDiff ℝ ((2 * m_ord : ℕ) : ℕ) A)
        (_ : ∀ y : S d, T_supp < ‖(N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d) - x₀‖ →
          A ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d)) = 0)
        (_ : ∀ k ≤ 2 * m_ord, ∀ y : Amb d, ‖iteratedFDeriv ℝ k A y‖ ≤ B * T ^ (-(k : ℝ))),
        let a_exp : ℝ := 2 * p - ((d : ℝ) - s)
        |stressOp d N x s T' A - stressOp d N x s W A| ≤
          C_cut * B * T_supp ^ d * W ^ (-a_exp) := by
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith only [hs_gt, this]
  have hp_pos : 0 < p := by linarith only [hsd, hp_lo]
  let a_exp : ℝ := 2 * p - ((d : ℝ) - s)
  have ha_pos : 0 < a_exp := by dsimp only [a_exp]; linarith only [hsd, hp_lo, hp_pos]
  obtain ⟨C_sh_dom, hC_sh_dom, hsh_dom⟩ := ptsDoubleOn_short_dominated_bound hd hs_pos hsd hc_sep
  obtain ⟨C_sh_s, hC_sh_s, hsh_s⟩ := ptsDoubleOn_biv_shell_supp_bound hd m_ord
  obtain ⟨C_biv, hC_biv, hbiv⟩ := stressShell_biv_deriv_bound (d := d) s m_ord (4 * C_rat) (by linarith only [hC_rat])
  obtain ⟨C_rad, hC_rad, hrad⟩ := radial_cutoff_iteratedFDeriv_bound (E := Amb d) (2 * m_ord)
  obtain ⟨C_vol, C_cnt, hC_vol, hC_cnt, hball_vc⟩ := ball_vol_and_pts_card_bounds hd hc_sep
  obtain ⟨C_big_one, hC_big_one, hbig_one⟩ := stressOp_big_shell_pou_bound hd m_ord
  have hcg_pos : 0 < Part4bGeomOps.c_geom d := Part4bGeomOps.c_geom_pos d hd
  let M_φ : ℝ := 2 * C_rad * (4 : ℝ) ^ (2 * m_ord)
  have hMφ_pos : 0 < M_φ := mul_pos (mul_pos two_pos (by linarith only [hC_rad])) (pow_pos (by norm_num) _)
  let C_short : ℝ := C_sh_dom * 2 * (C_cnt + C_cnt + C_vol) * (2 : ℝ) ^ a_exp
  have hCshort_nn : 0 ≤ C_short :=
    mul_nonneg (mul_nonneg (mul_nonneg hC_sh_dom.le two_pos.le) (by linarith only [hC_cnt, hC_vol]))
      (Real.rpow_nonneg two_pos.le _)
  let C_m : ℝ := max 4 (48 / Part4bGeomOps.c_geom d)
  have hCm_ge4 : 4 ≤ C_m := le_max_left _ _
  have h2neg_lt : (2 : ℝ) ^ (-a_exp) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [ha_pos])
  let C_geom_sum : ℝ := (1 - (2 : ℝ) ^ (-a_exp))⁻¹
  have hCgs_pos : 0 < C_geom_sum := inv_pos.mpr (by linarith only [h2neg_lt])
  let C_s_one : ℝ := C_sh_s * C_sc * C_sc * (C_biv * M_φ) * C_m ^ d
  have hCs1_nn : 0 ≤ C_s_one :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hC_sh_s]) hC_sc.le) hC_sc.le)
      (mul_nonneg (by linarith only [hC_biv]) hMφ_pos.le)) (pow_nonneg (by linarith only [hCm_ge4]) _)
  let C_b_one : ℝ := C_big_one * (8 / 3 : ℝ) ^ s * C_sc * C_sc * (C_biv * M_φ) *
    (4 / Part4bGeomOps.c_geom d) ^ d * (3 : ℝ) ^ a_exp
  have hCb1_nn : 0 ≤ C_b_one :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hC_big_one])
      (Real.rpow_nonneg (by norm_num) _)) hC_sc.le) hC_sc.le)
      (mul_nonneg (by linarith only [hC_biv]) hMφ_pos.le))
      (pow_nonneg (div_nonneg (by norm_num) hcg_pos.le) _)) (Real.rpow_nonneg (by norm_num) _)
  let C_small_sh : ℝ := C_s_one * (2 : ℝ) ^ a_exp * C_geom_sum
  have hCsm_nn : 0 ≤ C_small_sh := mul_nonneg (mul_nonneg hCs1_nn (Real.rpow_nonneg two_pos.le _)) hCgs_pos.le
  let C_big_sh : ℝ := 5 * C_b_one
  have hCbg_nn : 0 ≤ C_big_sh := mul_nonneg (by norm_num) hCb1_nn
  let C_cut : ℝ := C_short + C_small_sh + C_big_sh + 1
  have hCcut_pos : 0 < C_cut := by dsimp only [C_cut]; linarith only [hCshort_nn, hCsm_nn, hCbg_nn]
  refine ⟨C_cut, hCcut_pos, fun {N x} hcfg {x₀} hx₀ {W T T' T_supp B}
      hW1 hWT' hT'3R hT1 hT'T hTs1 _hTs3R _hWTs hB hbranch {A} hA_cd hA_supp hA_bd => ?_⟩
  let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hW_pos : 0 < W := by linarith only [hW1]
  have hT_pos : 0 < T := by linarith only [hT1]
  have hT'_pos : 0 < T' := by linarith only [hW1, hWT']
  have hTs_pos : 0 < T_supp := by linarith only [hTs1]
  have hA_norm : ∀ y : Amb d, ‖A y‖ ≤ B := fun y => by
    have := hA_bd 0 (Nat.zero_le _) y; simpa [norm_iteratedFDeriv_zero] using this
  let K_dy : ℕ := Nat.clog 2 (Nat.ceil (2 * T')) + 1
  let K_sh : Amb d → Amb d → ℝ := fun a b =>
    (stressChi (‖a - b‖ / T') - stressChi (‖a - b‖ / W)) * stressChi ‖a - b‖ *
      ‖a - b‖ ^ (-s - 2) * ⟪A a (a - b), a - b⟫_ℝ
  let K_shell : ℕ → Amb d → Amb d → ℝ := fun k a b =>
    (stressChi (‖a - b‖ / T') - stressChi (‖a - b‖ / W)) *
      rieszShellK (s + 2) ((2 : ℝ) ^ (k + 1)) (a - b) * ⟪A a (a - b), a - b⟫_ℝ
  rw [stressOp_cutoff_diff_decomp hd hcfg.hN hsd hW_pos hWT' hB hA_cd.continuous hA_norm]
  have hshort_bd : |ptsDoubleOn d N N N x x Set.univ Set.univ K_sh| ≤ C_short * B * T_supp ^ d * W ^ (-a_exp) := by
    obtain ⟨hvol_E, hcard_ball⟩ := hball_vc hcfg hx₀ hTs1
    exact stressOp_cutoff_diff_short_bound hd ha_pos hcfg
      hC_sh_dom hC_vol hC_cnt (fun h1 h2 => hsh_dom hcfg.hN h1 h2)
      hW1 hWT' hTs1 hB hvol_E hcard_ball hA_supp hA_norm
  have hcc_u : HasClippedCount d N N x p m_ord C_sc Set.univ := hasClippedCount_univ hcfg
  have hshells_tot : |∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x Set.univ Set.univ (K_shell k)| ≤
      (C_small_sh + C_big_sh) * B * T_supp ^ d * W ^ (-a_exp) := by
    have hsplit := dyadic_split_sum_bound (K_dy := K_dy) ha_pos hW_pos hT'3R
      (mul_nonneg (mul_nonneg hCs1_nn hB) (pow_nonneg hTs_pos.le d))
      (mul_nonneg (mul_nonneg hCb1_nn hB) (pow_nonneg hTs_pos.le d))
      (fun k => ptsDoubleOn d N N N x x Set.univ Set.univ (K_shell k))
      (fun k hk => by
        rw [ptsDoubleOn_congr (K₁ := K_shell k) (K₂ := fun _ _ => 0) (fun y₁ y₂ _ _ _ => ?_) hd,
          ptsDoubleOn_zero_kernel]
        by_cases hd2 : 2 * (2 : ℝ) ^ (k + 1) < ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖
        · dsimp only [K_shell]; rw [rieszShellK_supp (pow_pos two_pos _) (Or.inr hd2.le), mul_zero, zero_mul]
        · push Not at hd2
          have h1T' : stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / T') = 1 :=
            stressChi_one_of_Icc (div_nonneg (norm_nonneg _) hT'_pos.le) ((div_le_one hT'_pos).mpr (by linarith only [hd2, hk, hWT']))
          have h1W : stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / W) = 1 :=
            stressChi_one_of_Icc (div_nonneg (norm_nonneg _) hW_pos.le) ((div_le_one hW_pos).mpr (by linarith only [hd2, hk]))
          dsimp only [K_shell]; rw [h1T', h1W, sub_self, zero_mul, zero_mul])
      (fun k hk => by
        rw [ptsDoubleOn_congr (K₁ := K_shell k) (K₂ := fun _ _ => 0) (fun y₁ y₂ _ _ _ => ?_) hd,
          ptsDoubleOn_zero_kernel]
        by_cases hd2 : ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ (2 : ℝ) ^ (k + 1) / 2
        · dsimp only [K_shell]; rw [rieszShellK_supp (pow_pos two_pos _) (Or.inl hd2), mul_zero, zero_mul]
        · push Not at hd2
          have h0T' : stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / T') = 0 :=
            stressChi_zero_of_two_le (by rw [le_div_iff₀ hT'_pos]; linarith only [hd2, hk])
          have h0W : stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / W) = 0 :=
            stressChi_zero_of_two_le (by rw [le_div_iff₀ hW_pos]; linarith only [hd2, hk, hWT'])
          dsimp only [K_shell]; rw [h0T', h0W, sub_self, zero_mul, zero_mul])
      (fun k _ hk_hi h8rk => by
        let rk : ℝ := (2 : ℝ) ^ (k + 1)
        have hrk_pos : 0 < rk := pow_pos two_pos _
        have hrk1 : 1 ≤ rk := one_le_pow₀ (by norm_num)
        obtain ⟨Hk, hkeq, hcd, h0, hsupp, hbd⟩ :=
          stressOp_cutoff_shell_deriv m_ord hC_rad hbiv hrad hW_pos hT_pos hT'T hB hA_cd hA_bd k hk_hi
        rw [ptsDoubleOn_congr (K₁ := K_shell k) (K₂ := Hk) (fun _ _ _ _ _ => hkeq _ _) hd]
        have hHk_supp_a : ∀ y : S d, ∀ b : Amb d, T_supp < ‖R • (y : Amb d) - x₀‖ → Hk (R • (y : Amb d)) b = 0 :=
          fun y b hy => by rw [← hkeq]; dsimp only [K_shell]; rw [hA_supp y hy, zero_apply, inner_zero_left, mul_zero]
        have hM_nn : 0 ≤ C_biv * M_φ * B * rk ^ (-s) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hC_biv]) hMφ_pos.le) hB) (Real.rpow_nonneg hrk_pos.le _)
        have h1 := hsh_s hcfg.hN hp_pos.le hcc_u hcc_u hx₀ hTs_pos.le hrk1 h8rk hM_nn hcd h0 hsupp hHk_supp_a hbd
        exact stressOp_small_shell_alg (by linarith only [hC_sh_s]) hC_sc.le (by linarith only [hC_biv]) hMφ_pos.le
          hB hTs_pos hrk_pos hcg_pos hT'3R hk_hi hCm_ge4 (le_max_right _ _) hbranch h1)
      (fun k _ hk_hi h3R_lt => by
        have hcgTs : (Part4bGeomOps.c_geom d / 4) * R ≤ T_supp := by
          rcases hbranch with ⟨hT'small, _⟩ | h2
          · exfalso; linarith only [hT'small, hk_hi, h3R_lt]
          · exact h2
        obtain ⟨Hk, hkeq, hcd, h0, _, hbd⟩ :=
          stressOp_cutoff_shell_deriv m_ord hC_rad hbiv hrad hW_pos hT_pos hT'T hB hA_cd hA_bd k hk_hi
        rw [ptsDoubleOn_congr (K₁ := K_shell k) (K₂ := Hk) (fun _ _ _ _ _ => hkeq _ _) hd]
        have hMk_nn : 0 ≤ C_biv * M_φ * B := mul_nonneg (mul_nonneg (by linarith only [hC_biv]) hMφ_pos.le) hB
        have h1 := hbig_one hcfg.hN hs_pos hp_pos hcc_u hx₀ h3R_lt hMk_nn hcd h0 hbd
        dsimp only at h1
        exact stressOp_big_shell_alg ha_pos hW_pos hWT' hT'3R hR_pos hcg_pos hcgTs
          (by linarith only [hC_big_one]) hC_sc.le (by linarith only [hC_biv]) hMφ_pos.le hB h1)
    refine hsplit.trans_eq ?_
    dsimp only [C_small_sh, C_big_sh, C_geom_sum]; ring
  calc |ptsDoubleOn d N N N x x Set.univ Set.univ K_sh +
          ∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x Set.univ Set.univ (K_shell k)|
      ≤ |ptsDoubleOn d N N N x x Set.univ Set.univ K_sh| +
          |∑ k ∈ Finset.range K_dy, ptsDoubleOn d N N N x x Set.univ Set.univ (K_shell k)| := abs_add_le _ _
    _ ≤ C_short * B * T_supp ^ d * W ^ (-a_exp) +
          (C_small_sh + C_big_sh) * B * T_supp ^ d * W ^ (-a_exp) :=
        (add_le_add hshort_bd hshells_tot)
    _ = (C_short + C_small_sh + C_big_sh) * (B * T_supp ^ d * W ^ (-a_exp)) := by ring
    _ ≤ C_cut * (B * T_supp ^ d * W ^ (-a_exp)) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_cut]; linarith only [])
          (mul_nonneg (mul_nonneg hB (pow_nonneg hTs_pos.le _)) (Real.rpow_nonneg hW_pos.le _))
    _ = C_cut * B * T_supp ^ d * W ^ (-a_exp) := by ring

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5StressRecursion
