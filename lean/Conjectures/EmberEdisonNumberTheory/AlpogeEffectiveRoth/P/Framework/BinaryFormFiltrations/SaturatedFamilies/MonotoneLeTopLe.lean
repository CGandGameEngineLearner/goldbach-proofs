module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegrableOnLim
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.PullEqSum

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem subLeSubIffGt {J : Type} [Fintype J] (x y : J → M.F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    geodesicPoint (subInProof_42 x) (subInProof_42 y) t = subInProof_42 fun j => geodesicPoint (x j) (y j) t := by
  simp only [toNNRealIdentity_2 _ _ ht, stepIdentityExactsGt, stepIdentitySumIdentityGt]

theorem natAbsIdentity_11 (z : M.F) (a : ℝ) (q : ℕ) : subInProof_25 (z.shift a) q = (subInProof_25 z q).shift a := by
  ext1
  funext b
  simp only [L2Filtration.natAbsEqStep, stepIdentity_13, sub_right_comm]

namespace SaturatedFamily
variable (𝔟 limInProof_3 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}

theorem matrixIdentity_352 (hg : g.det ≠ 0) (z : M.F) (a : ℝ) (q : ℕ) :
    𝔟.matrixInProof_209 g (z.shift a) q = 𝔟.matrixInProof_209 g z q + a * 𝔟.rank * q := by
  rw [matrixInProof_209, matrixInProof_209, natAbsIdentity_11, L2Filtration.matrixIdentity_33, L2Filtration.matrixIdentityEq, FiniteMassSubmoduleSystem.subCardEq, 𝔟.mulIdentity_17 hg]
  ring

theorem constEqMatrix_3 (hg : g.det ≠ 0) (S : M.Sub Unit) (z : M.F) (q : ℕ) :
    (const S).matrixInProof_209 g z q = conePairing (L2Filtration.ofLatticeElement S) z * q := by
  rw [matrixInProof_209, constIdentity S hg, stepExactsGt, subInProof_25, subInProof_25, matrixIdentity_142, matrixIdentity_142, ← Finset.sum_sub_distrib]
  simp [L2Filtration.matrixIdentity_33, matrixIdentity z, mul_comm]

theorem stepBoundInProof_36 (q : ℕ) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (a : ℝ) :
    𝔟.stepInProof_5 g q z a ≤ 𝔟.stepInProof_5 g q z' a :=
  FiniteMassSubmoduleSystem.strictMono_rank.monotone (inf_le_inf_left _ (subTopUniqueLe fun _ => h _))

theorem matrixBound_98 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) : 𝔟.matrixInProof_209 g z q ≤ 𝔟.matrixInProof_209 g z' q := by
  rw [← sub_nonneg, matrixEqStep]
  exact integral_nonneg fun a => sub_nonneg.2 (𝔟.stepBoundInProof_36 q h a)

theorem matrixBound_94 (hConstBound : limInProof_3 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) :
    limInProof_3.matrixInProof_209 g z' q - limInProof_3.matrixInProof_209 g z q ≤ 𝔟.matrixInProof_209 g z' q - 𝔟.matrixInProof_209 g z q := by
  rw [matrixEqStep, matrixEqStep]
  refine integral_mono (limInProof_3.integrableGtStep_11 g q z' z) (𝔟.integrableGtStep_11 g q z' z) fun a => ?_
  have le := RealValuedLattice.relBound_3 (inf_le_inf_left (𝔟.supportMemIdeal g q) ((subTopUniqueLe fun _ => h _ :
    (subInProof_25 z q).step a ≤ (subInProof_25 z' q).step a))) (limInProof_3.supportMemIdeal g q)
  simp only [RealValuedLattice.rel, inf_right_comm _ _ (limInProof_3.supportMemIdeal g q), inf_eq_right.2 (iSupMonoSubmoduleSystemLe_2 hConstBound g q)] at le
  exact sub_le_sub_iff.2 ((add_comm _ _).trans_le (sub_le_sub_iff.1 le))

theorem matrixIdentity_298 {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (z : M.F) (q : ℕ) : 𝔟.matrixInProof_209 g' z q = 𝔟.matrixInProof_209 g z q := by
  have step : ∀ (y : M.F) b, 𝔟.stepInProof_5 g' q y b = 𝔟.stepInProof_5 g q y b := fun y b =>
    𝔟.hgMatrixEq_3 hg hg' h q fun i j hij => y.anti (sub_le_sub_left (Nat.cast_le.2 hij) b)
  simp only [integrableEqStep_2, step]

theorem appMatrix_3 {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (z : M.F) (q : ℕ) :
    (𝔟.hom φ).matrixInProof_209 g (FiniteMassSubmoduleSystem.mapFiltration φ hφ z) q = 𝔟.matrixInProof_209 g z q := by
  have step : ∀ (y : M.F) b, (𝔟.hom φ).stepInProof_5 g q (FiniteMassSubmoduleSystem.mapFiltration φ hφ y) b = 𝔟.stepInProof_5 g q y b := fun y b =>
    𝔟.appMatrix_4 φ hφ g q fun i => y.step (b - i)
  have zero : (0 : N.F) = FiniteMassSubmoduleSystem.mapFiltration φ hφ 0 := (L2Filtration.constIdentity_6 _ _ _ 0).symm
  simp only [integrableEqStep_2, zero, step]

theorem pullEqStep (Λ : Frobenius K) (s : OnePoint K) (m : ℕ) (z : M.F) (a : ℝ) :
    (𝔟.pull Λ).stepInProof_5 (toZeroMatrix s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a =
      ∑ r : Fin Λ.q, 𝔟.stepInProof_5 (toZeroMatrix (Λ.up 1 s)) m z ((a - (r : ℕ)) / Λ.q) := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [stepInProof_5, pullEqSum]
  refine Finset.sum_congr rfl fun r _ => congrArg _ (funext fun j => ?_)
  rw [L2Filtration.stepBoundInProof (by exact_mod_cast Λ.q_pos.ne')]
  congr 1
  push_cast
  field_simp
  ring

theorem pullEqMatrix (Λ : Frobenius K) (s : OnePoint K) (m : ℕ) (z : M.F) :
    (𝔟.pull Λ).matrixInProof_209 (toZeroMatrix s) ((Λ.q : ℝ≥0) • z) (Λ.q * m) =
      Λ.q * (Λ.q * 𝔟.matrixInProof_209 (toZeroMatrix (Λ.up 1 s)) z m) := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  have int := 𝔟.integrableGtStep_11 (toZeroMatrix (Λ.up 1 s)) m z 0
  rw [integrableEqStep_2, ← RadialMetricAction.valueEqZero_10 (X := M.F) (Λ.q : ℝ≥0)]
  simp only [pullEqStep, ← Finset.sum_sub_distrib]
  rw [integral_finsetSum _ fun (r : Fin Λ.q) _ => (int.comp_div hq).comp_sub_right (r : ℕ),
    Finset.sum_congr rfl fun (r : Fin Λ.q) _ => (integral_sub_right_eq_self (fun a =>
      𝔟.stepInProof_5 (toZeroMatrix (Λ.up 1 s)) m z (a / Λ.q) - 𝔟.stepInProof_5 (toZeroMatrix (Λ.up 1 s)) m 0 (a / Λ.q)) (r : ℕ)),
    Measure.integral_comp_div fun a => 𝔟.stepInProof_5 (toZeroMatrix (Λ.up 1 s)) m z a - 𝔟.stepInProof_5 (toZeroMatrix (Λ.up 1 s)) m 0 a,
    ← integrableEqStep_2]
  simp

theorem addIdentity_260 {N : FiniteMassSubmoduleSystem.{0} K} {𝔠 : SaturatedFamily N} {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) {z : M.F} {z' : N.F} {m : ℝ} (h : ∀ q, 𝔠.matrixInProof_209 g' z' q = 𝔟.matrixInProof_209 g z q + m * q) :
    𝔠.isIntegralToSubring g' z' = 𝔟.isIntegralToSubring g z + m := by
  refine tendsto_nhds_unique (𝔠.tendstoGtMatrix_3 hg' z') (((𝔟.tendstoGtMatrix_3 hg z).add_const m).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [h, add_div, mul_div_cancel_right₀ _ (by positivity)]

theorem monotoneLeTopLe : 𝔟.rank ≤ M.mass := by
  rw [← 𝔟.tendstoNhdsUniqueEq (p := (1, 0)) (by simp)]
  exact FiniteMassSubmoduleSystem.strictMono_rank.monotone le_top

end SaturatedFamily
end BinaryForms
end ArithmeticProofFramework
