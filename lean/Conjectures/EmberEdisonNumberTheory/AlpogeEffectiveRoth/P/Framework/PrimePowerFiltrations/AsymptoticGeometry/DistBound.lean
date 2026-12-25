module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.AsymptoticDist

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IntegralMonoUltrafilterTheory
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

instance (x y : M.F) : IsFiniteMeasure (differenceMeasure x y) := by unfold differenceMeasure; infer_instance

theorem memLpGt (x y : M.F) : MemLp (fun t : ℝ => t) 2 (differenceMeasure x y) :=
  (memLp_map_measure_iff (by fun_prop) (by fun_prop)).2 ((L2Filtration.memLpGtMeasure x y).sub (L2Filtration.memLpGtMeasure_2 x y))

theorem integralEqDist (x y : M.F) : ∫ t, t ^ 2 ∂differenceMeasure x y = dist x y ^ 2 := by
  rw [L2Filtration.dist_sq_eq_integral_sq_sub, differenceMeasure, integral_map (by fun_prop) (by fun_prop)]

theorem realIdentity_8 (x y : M.F) : (differenceMeasure x y).real Set.univ = M.mass := by
  rw [differenceMeasure, map_measureReal_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, L2Filtration.measureIdentity_5]
  rfl

theorem integrableGtMax {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) (A : ℝ) :
    Integrable (fun t : ℝ => (max (|t| - A) 0) ^ 2) μ :=
  ((h.abs.sub (memLp_const A)).sup (memLp_const 0)).integrable_sq

theorem tendstoGtDist_3 {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) :
    Tendsto (fun A : ℝ => ∫ t, (max (|t| - A) 0) ^ 2 ∂μ) atTop (𝓝 0) := by
  have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun (A : ℝ) (t : ℝ) => (max (|t| - A) 0) ^ 2) (f := fun _ => 0) (fun t => t ^ 2)
    (.of_forall fun A => by fun_prop) ?_ h.integrable_sq (ae_of_all _ fun t => ?_)
  · simpa using this
  · filter_upwards [eventually_ge_atTop 0] with A hA
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs t]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (abs_nonneg t)) 2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |t|] with A hA
    rw [max_eq_right (by linarith), zero_pow two_ne_zero]

theorem distLeMax (x y : M.F) (A : ℝ) :
    dist x y ^ 2 ≤ 2 * (∫ t, (max (|t| - A) 0) ^ 2 ∂differenceMeasure x y) + 2 * A ^ 2 * M.mass := by
  have int := integrableGtMax (memLpGt x y) A
  rw [← integralEqDist, ← realIdentity_8 x y, mul_comm (2 * A ^ 2), ← smul_eq_mul (Measure.real _ _),
    ← integral_const, ← integral_const_mul, ← integral_add (int.const_mul 2) (integrable_const _)]
  refine integral_mono (memLpGt x y).integrable_sq ((int.const_mul 2).add (integrable_const _)) fun t => ?_
  have h₁ : |t| ≤ max (|t| - A) 0 + A := by linarith [le_max_left (|t| - A) 0]
  have h₂ := pow_le_pow_left₀ (abs_nonneg t) h₁ 2
  rw [sq_abs] at h₂
  dsimp only
  nlinarith [sq_nonneg (max (|t| - A) 0 - A)]

theorem matrixIdentity_31 {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (V x : X) :
    conePairing V (x ⊞₂ V) = conePairing V x + conePairing V V := by
  have h₁ := integrableOnEqIoi V (V ⊞₂ x)
  rw [distIdentity_4, powEqMatrix] at h₁
  rw [boxMidIdentityEq, matrixEqPow]
  linarith

theorem distBound_199 (V x y : M.F) (t : ℝ≥0) : asymptoticDist V x y ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ t

theorem distBound_225 (V x y : M.F) : asymptoticDist V x y ≤ dist (x ⊞₂ V) (y ⊞₂ V) := by
  simpa only [one_smul] using distBound_199 V x y 1

theorem distIdentity_66 {V u u' : M.F} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') : asymptoticDist V u u' = dist u u' := by
  simp only [asymptoticDist, distIdentity_6 V u u' h, ciInf_const]

theorem distIdentity_83 {V u u' : M.F} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') :
    asymptoticDist V (u ⊞₂ V) (u' ⊞₂ V) = dist u u' := by
  have shift : ∀ (x : M.F) (t : ℝ≥0), (x ⊞₂ V) ⊞₂ t • V = x ⊞₂ (1 + t) • V := fun x t => by
    rw [← addIdentity_28, one_smul]
  simp only [asymptoticDist, shift, distIdentity_6 V u u' h, ciInf_const]

theorem distIdentity_102 (V x : M.F) : asymptoticDist V x V = dist x V := distIdentity_66 (matrixIdentity_31 V x)

theorem xIdentityEq (V u : M.F) : differenceMeasure (u ⊞₂ V) V = differenceMeasure u 0 := by
  simpa only [xIdentity] using measureIdentity_17 V u 0 (by simp)

theorem matrixLeDist_4 (V x u : M.F) :
    conePairing x u - conePairing V u ≤ (dist x V ^ 2 + radius u ^ 2 - asymptoticDist V x (u ⊞₂ V) ^ 2) / 2 := by
  have h₁ := pow_le_pow_left₀ (distMeasureNonneg V x (u ⊞₂ V)) (distMeasureLeDist V x (u ⊞₂ V)) 2
  rw [integrableOnEqIoi, powEqMatrix] at h₁
  have h₂ := matrixBound x u V
  rw [integrableOnEqIoi, matrixIdentity V u]
  linarith

theorem distIdentity_68 {V x y z : M.F} (h : conePairing V (x ⊞₂ y) = conePairing V x + conePairing V y) (e : x ⊞₂ y = z ⊞₂ V) :
    dist z V ^ 2 = 2 * dist x V ^ 2 + 2 * dist y V ^ 2 - dist x y ^ 2 := by
  have h₁ := distIdentity_6 V z V (matrixIdentity_31 V z) 1
  have two : V ⊞₂ V = (2 : ℝ≥0) • V := by
    simpa only [one_smul, one_add_one_eq_two] using addIdentity_5 1 1 V
  rw [one_smul, ← e, two] at h₁
  rw [← h₁, integrableOnEqIoi, powEqMatrix, valuationIdentity_3, matrixIdentity_2, matrixIdentity _ V, h, integrableOnEqIoi, integrableOnEqIoi, integrableOnEqIoi,
    matrixIdentity x V, matrixIdentity y V]
  push_cast
  ring

theorem distBound_128 {V x y z : M.F} (e : x ⊞₂ y = z ⊞₂ V) : asymptoticDist V z x ≤ dist y V := by
  refine (distBound_225 V z x).trans ?_
  rw [← e]
  simpa only [dist_self, zero_add] using distBound x y x V

end ArithmeticProofFramework.ResidueGeometry.IntegralMonoUltrafilterTheory
