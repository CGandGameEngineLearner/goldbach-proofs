module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.Trunc
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

private theorem integralIdentity_26 {f f' : ℝ → ℝ} (hf : Integrable f) (R : ℝ) (low : ∀ a ≤ R, f' a = f a)
    (high : ∀ a > R, f' a = f (a - 1)) : ∫ a, f' a = (∫ a, f a) + ∫ a in (R - 1)..R, f a := by
  have e : f' = fun a => (Set.Iic R).indicator f a + (Set.Ioi (R - 1)).indicator f (a - 1) := funext fun a => by
    rcases le_or_gt a R with h | h
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 h), Set.indicator_of_notMem (by simpa using h), low a h, add_zero]
    · rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_mem (by simpa using h), high a h, zero_add]
  rw [e, integral_add (hf.indicator measurableSet_Iic) ((hf.indicator measurableSet_Ioi).comp_sub_right 1),
    integral_sub_right_eq_self ((Set.Ioi (R - 1)).indicator f) 1, integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi,
    ← intervalIntegral.integral_Iic_add_Ioi (b := R - 1) hf.integrableOn hf.integrableOn,
    ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  ring

private theorem tendstoGtAtTop_71 {c : ℕ → ℝ} {N : ℕ} {m : ℝ} (h : ∀ q ≥ N, c (q + 1) = c q + m) :
    Tendsto (fun q : ℕ => c q / q) atTop (𝓝 m) := by
  have lin : ∀ q ≥ N, c q = c N - N * m + q * m := fun q hq => by
    induction q, hq using Nat.le_induction with
    | base => ring
    | succ q hq ih => rw [h q hq, ih]; push_cast; ring
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (c N - N * m)).add_const m
  rw [zero_add] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with q hq h0
  have : (q : ℝ) ≠ 0 := by positivity
  rw [lin q hq]
  field_simp

private theorem existsTendstoAtTop_2 {c : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ (c' : ℕ → ℝ) (m : ℝ), Tendsto c' atTop (𝓝 m) ∧ ∀ q, |c q - c' q| ≤ ε) :
    ∃ m, Tendsto c atTop (𝓝 m) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨c', m, lim, isOpenMemTarget⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 lim.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun q hq => ?_⟩
  have h₁ := abs_le.1 (isOpenMemTarget q)
  have h₂ := abs_le.1 (isOpenMemTarget N)
  have h₃ := abs_lt.1 (hN q hq)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

section
variable {J : Type} [Fintype J]
theorem distIdentity_61 (x y : J → M.F) : dist (subInProof_42 x) (subInProof_42 y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [integrableOnEqIoi, ← matrixEqPow, matrixIdentity_142, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem stepExactsGt (S : J → M.Sub Unit) : L2Filtration.ofLatticeElement (piSubspace S) = subInProof_42 fun j => L2Filtration.ofLatticeElement (S j) := by
  ext1
  funext a
  change _ = piSubspace fun j => (L2Filtration.ofLatticeElement (S j)).step a
  simp only [L2Filtration.stepEqBot_2]
  split_ifs
  exacts [subEqTop.symm, rfl, subEqBot_6.symm]
end

theorem stepIdentity_13 (z : M.F) (q : ℕ) (a : ℝ) : (subInProof_25 z q).step a = piSubspace fun i : Fin q => z.step (a - (i : ℕ)) := rfl

theorem distIdentity_40 (z z' : M.F) (q : ℕ) : dist (subInProof_25 z q) (subInProof_25 z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, subInProof_25, subInProof_25, distIdentity_61]
  simp [L2Filtration.distIdentity_17]

theorem lowTopLeIff {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) : z.LowStepFtopData R where
  low a ha := top_le_iff.1 (h.2.1 ▸ z.anti ha)
  high a ha := by
    rw [h.1 a, ← le_bot_iff, ← h.2.2]
    refine z.anti ?_
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    exact_mod_cast this

namespace SaturatedFamily
variable (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}

def matrixInProof_209 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) : ℝ :=
  conePairing (subInProof_25 z q) (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) - conePairing (subInProof_25 (0 : M.F) q) (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q))

def stepInProof_5 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z : M.F) (a : ℝ) : ℝ := 𝔟.truncInProof g q fun i => z.step (a - i)

theorem integrableGtStep_11 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z z' : M.F) :
    Integrable fun a => 𝔟.stepInProof_5 g q z a - 𝔟.stepInProof_5 g q z' a := by
  have := (L2Filtration.integrableGtStep (𝔟.supportMemIdeal g q) (subInProof_25 z q)).sub
    (L2Filtration.integrableGtStep (𝔟.supportMemIdeal g q) (subInProof_25 z' q))
  exact this.congr (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)

theorem matrixEqStep (g : Matrix (Fin 2) (Fin 2) K) (z z' : M.F) (q : ℕ) :
    𝔟.matrixInProof_209 g z q - 𝔟.matrixInProof_209 g z' q = ∫ a, (𝔟.stepInProof_5 g q z a - 𝔟.stepInProof_5 g q z' a) := by
  rw [matrixInProof_209, matrixInProof_209, sub_sub_sub_cancel_right, matrixIdentity, matrixIdentity (subInProof_25 z' q), L2Filtration.stepIdentity_3,
    L2Filtration.stepIdentity_3, ← integral_sub (L2Filtration.integrableGtStep _ _) (L2Filtration.integrableGtStep _ _)]
  exact integral_congr_ae (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)

theorem matrixEqZero_32 (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : 𝔟.matrixInProof_209 g 0 q = 0 := sub_self _

theorem integrableEqStep_2 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) :
    𝔟.matrixInProof_209 g z q = ∫ a, (𝔟.stepInProof_5 g q z a - 𝔟.stepInProof_5 g q 0 a) := by
  rw [← matrixEqStep, matrixEqZero_32, sub_zero]

variable (hg : g.det ≠ 0)
include hg

theorem stepIdentity_78 {z : M.F} {R : ℝ} (hz : z.LowStepFtopData R) {q : ℕ} {a : ℝ} (h : a ≤ q - R) (n : ℕ) :
    𝔟.stepInProof_5 g (q + n) z a = 𝔟.stepInProof_5 g q z a + n * 𝔟.rank :=
  𝔟.addIdentity_177 hg (fun i hi => hz.low _ (by linarith [(Nat.cast_le (α := ℝ)).2 hi])) n

theorem stepIdentity_72 {z : M.F} {R : ℝ} (hz : z.LowStepFtopData R) (q : ℕ) {a : ℝ} (h : R < a) :
    𝔟.stepInProof_5 g (q + 1) z a = 𝔟.stepInProof_5 g q z (a - 1) := by
  rw [stepInProof_5, 𝔟.addIdentity_150 hg (hz.high _ (by simpa using h)), stepInProof_5]
  simp only [Nat.cast_succ, sub_sub, add_comm]

theorem stepEqMul {R : ℕ} {a : ℝ} (h : a ∈ Set.Ioc (R - 1 : ℝ) R) : 𝔟.stepInProof_5 g (2 * R) 0 a = R * 𝔟.rank := by
  have bot : ∀ i < R, (0 : M.F).step (a - i) = ⊥ := fun i hi => by
    have : (i : ℝ) + 1 ≤ R := by exact_mod_cast hi
    exact L2Filtration.constEqBot_3 (by linarith [h.1])
  have top := 𝔟.addIdentity_177 hg (q := 0) (X := fun i => (0 : M.F).step (a - (i + R : ℕ)))
    (fun i _ => L2Filtration.constEqTop_2 (by push_cast; linarith [h.2, i.cast_nonneg (α := ℝ)])) R
  rw [valueEqZero_173, zero_add, zero_add] at top
  rw [two_mul, stepInProof_5, 𝔟.addIdentity_246 hg R bot, top]

theorem matrixIdentity_699 {z : M.F} {R : ℕ} (hz : z.LowStepFtopData R) {q : ℕ} (hq : 2 * R ≤ q) : 𝔟.matrixInProof_209 g z (q + 1) =
    𝔟.matrixInProof_209 g z q + ∫ a in (R - 1 : ℝ)..R, (𝔟.stepInProof_5 g (2 * R) z a - R * 𝔟.rank) := by
  have h0 : (0 : M.F).LowStepFtopData R := L2Filtration.antiInProof.mono R.cast_nonneg
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [integrableEqStep_2, integrableEqStep_2, integralIdentity_26 (𝔟.integrableGtStep_11 g (2 * R + n) z 0) R]
  · congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)
    rw [Set.uIoc_of_le (by linarith)] at ha
    have le : a ≤ (2 * R : ℕ) - R := by push_cast; linarith [ha.2]
    rw [𝔟.stepIdentity_78 hg hz le, 𝔟.stepIdentity_78 hg h0 le, 𝔟.stepEqMul hg ha]
    ring
  · intro a ha
    have le : a ≤ (2 * R + n : ℕ) - R := by push_cast; linarith [n.cast_nonneg (α := ℝ)]
    rw [𝔟.stepIdentity_78 hg hz le, 𝔟.stepIdentity_78 hg h0 le]
    ring
  · intro a ha
    rw [𝔟.stepIdentity_72 hg hz _ ha, 𝔟.stepIdentity_72 hg h0 _ ha]

theorem matrixDist (z z' : M.F) (q : ℕ) :
    |𝔟.matrixInProof_209 g z q / q - 𝔟.matrixInProof_209 g z' q / q| ≤ √𝔟.rank * dist z z' := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp only [Nat.cast_zero, div_zero, sub_zero, abs_zero]
    positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h := matrixLeDist_2 (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) (subInProof_25 z q) (subInProof_25 z' q)
  rw [← Real.sqrt_sq (valueNonneg _), L2Filtration.powIdentity_5, FiniteMassSubmoduleSystem.subCardEq, 𝔟.mulIdentity_17 hg, distIdentity_40,
    Real.sqrt_mul hq'.le, mul_mul_mul_comm, Real.mul_self_sqrt hq'.le] at h
  rw [← sub_div, abs_div, abs_of_pos hq', div_le_iff₀' hq', matrixInProof_209, matrixInProof_209, sub_sub_sub_cancel_right, matrixIdentity,
    matrixIdentity (subInProof_25 z' q)]
  exact h

theorem tendstoGtMatrix_19 {z : M.F} {R : ℕ} (hz : z.LowStepFtopData R) : Tendsto (fun q : ℕ => 𝔟.matrixInProof_209 g z q / q)
    atTop (𝓝 (∫ a in (R - 1 : ℝ)..R, (𝔟.stepInProof_5 g (2 * R) z a - R * 𝔟.rank))) :=
  tendstoGtAtTop_71 fun _ hq => 𝔟.matrixIdentity_699 hg hz hq

theorem tendstoGtMatrix_3 (z : M.F) : Tendsto (fun q : ℕ => 𝔟.matrixInProof_209 g z q / q) atTop (𝓝 (𝔟.isIntegralToSubring g z)) := by
  refine tendsto_nhds_limUnder (existsTendstoAtTop_2 fun ε hε => ?_)
  have lim := (L2Filtration.tendstoGtDist_2 z).const_mul √𝔟.rank
  rw [mul_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hε).exists
  exact ⟨_, _, 𝔟.tendstoGtMatrix_19 hg (R := n) (L2Filtration.lowIteEqLeft z n),
    fun q => (𝔟.matrixDist hg _ _ q).trans hn.le⟩

theorem stepIdentity_47 {z : M.F} {R : ℕ} (hz : z.LowStepFtopData R) :
    𝔟.isIntegralToSubring g z = ∫ a in (R - 1 : ℝ)..R, (𝔟.stepInProof_5 g (2 * R) z a - R * 𝔟.rank) :=
  tendsto_nhds_unique (𝔟.tendstoGtMatrix_3 hg z) (𝔟.tendstoGtMatrix_19 hg hz)

theorem subLeDist_18 (z z' : M.F) : |𝔟.isIntegralToSubring g z - 𝔟.isIntegralToSubring g z'| ≤ √𝔟.rank * dist z z' :=
  le_of_tendsto' ((𝔟.tendstoGtMatrix_3 hg z).sub (𝔟.tendstoGtMatrix_3 hg z')).abs (𝔟.matrixDist hg z z')

end SaturatedFamily
end BinaryForms
end ArithmeticProofFramework
