module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.LinearMapMulLeft
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace BinaryForms
namespace submoduleInProof_28
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

theorem sumIdentity_208 {J : Type} [Fintype J] (x : J → M.F) : (subInProof_42 x).firstMoment = ∑ j, (x j).firstMoment := by
  have one : subInProof_42 (fun _ : J => (L2Filtration.const 1 : M.F)) = L2Filtration.const 1 := L2Filtration.ext (funext fun a => by
    change piSubspace (fun _ => (L2Filtration.const 1 : M.F).step a) = _
    simp only [L2Filtration.constEqBot]
    split_ifs
    exacts [subEqTop, subEqBot_6])
  simpa only [one, L2Filtration.matrixEqMul, one_mul] using matrixIdentity_142 (fun _ => L2Filtration.const 1) x

theorem subEqMul_6 (q : ℕ) : totalRank (M.Sub (Fin q)) = q * M.mass :=
  (FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass (M := M) (ι := Fin q)).trans (by rw [Fintype.card_fin])

theorem addIdentity_422 (z : M.F) (q : ℕ) : (subInProof_25 z q).firstMoment = (subInProof_25 (0 : M.F) q).firstMoment + q * z.firstMoment := by
  simp only [subInProof_25, sumIdentity_208, L2Filtration.natAbsEqAdd, L2Filtration.valueEqZero_6, zero_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_comm]

theorem stepIdentity_13 (z : M.F) (q : ℕ) (a : ℝ) : (subInProof_25 z q).step a = piSubspace fun i : Fin q => z.step (a - (i : ℕ)) := rfl

theorem natAbsIdentity_11 (z : M.F) (c : ℝ) (q : ℕ) : subInProof_25 (z.shift c) q = (subInProof_25 z q).shift c :=
  L2Filtration.ext (funext fun a => by simp only [stepIdentity_13, L2Filtration.natAbsEqStep, sub_right_comm])

theorem natAbsIdentity_9 {L : Type*} [CompleteRankLattice L] {t : ℝ≥0} (ht : t ≠ 0) (x : L2Filtration L) (c : ℝ) :
    t • x.shift c = (t • x).shift (t * c) := L2Filtration.ext (funext fun a => by
  rw [L2Filtration.natAbsEqStep, L2Filtration.stepBoundInProof ht, L2Filtration.stepBoundInProof ht, L2Filtration.natAbsEqStep, sub_div,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)])

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

theorem mulIdentity_640 (c : SaturatedFiltration M) {p : K × K} (hp : p ≠ 0) (q : ℕ) : (c.supportMemIdeal g hg q).firstMoment = q * (c.fiber p).firstMoment := by
  rw [L2Filtration.stepIdentity_16, L2Filtration.stepIdentity_16, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have h₁ : val ((c.supportMemIdeal g hg q).step a) = q * (c.step a).rank := (c.step a).mulIdentity_17 hg q
  have h₂ : val ((c.fiber p).step a) = (c.step a).rank := (c.step a).tendstoNhdsUniqueEq hp
  simp only [h₁, h₂, subEqMul_6, mul_sub, mul_ite, mul_zero]
  rfl

include hg in
theorem addMembership_31 (𝔟 : SaturatedFamily M) {m n : ℕ} {y : Fin (m + n) → M.W} (hy : y ∈ (𝔟.supportMemIdeal g (m + n)).1)
    (h : ∀ i : Fin (m + n), (i : ℕ) < n → y i = 0) :
    (fun j : Fin m => y ⟨n + j, by omega⟩) ∈ (𝔟.supportMemIdeal g m).1 := by
  rw [← 𝔟.comapSubmoduleIdentity_12 hg m n, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction]
  convert hy using 1
  funext r
  simp only [arithmeticActionEqSum, polyMulMatrix, ← pow_add, coeff_X_pow]
  rcases lt_or_ge (r : ℕ) n with hr | hr
  · rw [h r hr]
    exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by omega), zero_smul]
  · rw [Finset.sum_eq_single ⟨r - n, by omega⟩ (fun j _ hj => ?_) (by simp)]
    · simp [Nat.add_sub_cancel' hr]
    · rw [ite_eq_right fun h' => hj (Fin.ext (by simp only; omega)), zero_smul]

variable [Infinite K] (D : Data M k) (hk : 2 ≤ k) (hoff : D.subalgebraMvPolynomial (onePointMatrix g)) {ξ : ℝ≥0} (hξ : (k : ℝ) - 2 ≤ ξ)
  (h0 : ξ ≠ 0)
include hk hoff hξ h0

theorem invNeZeroLowEq (q : ℕ) : subInProof_25 (0 : M.F) q ⊞₂ ξ⁻¹ • D.saturatedFiltration.supportMemIdeal g hg q = subInProof_25 (ξ⁻¹ • D.saturatedFiltration.fiber (onePointMatrix g)) q := by
  refine L2Filtration.zIdentity_6 (fun a b y hy => ?_) ?_
  · obtain ⟨h₁, h₂⟩ := hy
    rw [L2Filtration.stepBoundInProof (inv_ne_zero h0)] at h₂
    have low : ∀ i : Fin q, ((i : ℕ) : ℝ) < a → y i = 0 := fun i hi => by
      have := (iffEquivIdentity (fun i : Fin q => (0 : M.F).step (a - (i : ℕ))) y).1 h₁ i
      rw [L2Filtration.stepEqBot, ite_eq_right (by linarith)] at this
      exact congrFun this ()
    refine (iffEquivIdentity (fun i : Fin q => (ξ⁻¹ • D.saturatedFiltration.fiber (onePointMatrix g)).step (a + b - (i : ℕ))) y).2 fun i => ?_
    rcases lt_or_ge (i : ℕ) ⌈a⌉₊ with hi | hi
    · rw [low i (Nat.lt_ceil.1 hi)]
      exact zero_mem _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hi.trans i.2.le)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    have tail := stepBoundInProof_8 D hk hg hoff _ m (addMembership_31 hg _ h₂ fun i hi => low i (Nat.lt_ceil.1 hi))
    have := (iffEquivIdentity _ _).1 tail ⟨j, by omega⟩
    simp only [← hj, Fin.eta] at this
    rw [L2Filtration.stepBoundInProof (inv_ne_zero h0)]
    refine (D.saturatedFiltration.fiber (onePointMatrix g)).anti ?_ this
    rw [NNReal.coe_inv, div_inv_eq_mul, div_inv_eq_mul, hj, Nat.cast_add]
    nlinarith [Nat.le_ceil a, ξ.coe_nonneg, mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg j)]
  · rw [addIdentity_422, L2Filtration.mulIdentity_2, L2Filtration.mulIdentity_2, mulIdentity_640 hg _ hoff.1, mul_left_comm]

theorem matrixBound_224 (q : ℕ) (y : L2Filtration (M.Sub (Fin q))) : conePairing (D.saturatedFiltration.supportMemIdeal g hg q) y / ξ ≤
    conePairing (subInProof_25 (ξ⁻¹ • D.saturatedFiltration.fiber (onePointMatrix g)) q) y - conePairing (subInProof_25 (0 : M.F) q) y := by
  have := matrixBound y (subInProof_25 (0 : M.F) q) (ξ⁻¹ • D.saturatedFiltration.supportMemIdeal g hg q)
  rw [invNeZeroLowEq hg D hk hoff hξ h0, matrixIdentity_2, NNReal.coe_inv, ← div_eq_inv_mul] at this
  simp only [matrixIdentity _ y]
  linarith

include hg in
theorem geOfTendstoEventuallyGtAtTopLe (c : SaturatedFiltration M) : D.saturatedFiltration.limUnderCofinite c / ξ ≤ c.isIntegralToSubring g (ξ⁻¹ • D.saturatedFiltration.fiber (onePointMatrix g)) := by
  refine ge_of_tendsto (c.tendstoGtMatrix_2 hg _) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  rw [le_div_iff₀ (Nat.cast_pos.2 hq), div_mul_eq_mul_div, mul_comm]
  exact (div_le_div_of_nonneg_right (D.saturatedFiltration.mulLeMatrix_7 hg c q) ξ.coe_nonneg).trans (matrixBound_224 hg D hk hoff hξ h0 q _)

include hg in
theorem distBound_149 (hM : M.mass = 1) (z : M.F) :
    radius (D.saturatedFiltration.fiber (onePointMatrix g)).shiftByNegFirstMoment ^ 2 / ξ - dist z.shiftByNegFirstMoment (ξ⁻¹ • (D.saturatedFiltration.fiber (onePointMatrix g)).shiftByNegFirstMoment) * radius (D.saturatedFiltration.fiber (onePointMatrix g)).shiftByNegFirstMoment
      + z.firstMoment * (D.saturatedFiltration.fiber (onePointMatrix g)).firstMoment ≤ D.saturatedFiltration.isIntegralToSubring g z := by
  refine ge_of_tendsto (D.saturatedFiltration.tendstoGtMatrix_2 hg _) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  have key := matrixBound_224 hg D hk hoff hξ h0 q ((D.saturatedFiltration.supportMemIdeal g hg q).shift (-(D.saturatedFiltration.fiber (onePointMatrix g)).firstMoment))
  have logInProof_21 := mulIdentity_640 hg D.saturatedFiltration hoff.1 q
  have oneLeMulOfOneLeOfOneLe_3 := D.saturatedFiltration.powEqMul_10 hg q
  rw [D.saturatedFiltration.powIdentity_8 hoff.1] at oneLeMulOfOneLeOfOneLe_3
  set h := D.saturatedFiltration.fiber (onePointMatrix g)
  set H := D.saturatedFiltration.supportMemIdeal g hg q
  have m0 : (H.shift (-h.firstMoment)).firstMoment = 0 := by rw [L2Filtration.natAbsEqAdd, logInProof_21, subEqMul_6, hM]; ring
  have hMatrixEqPow_5 : conePairing H (H.shift (-h.firstMoment)) = q * radius h.shiftByNegFirstMoment ^ 2 := by
    rw [L2Filtration.matrixIdentity_26, matrixEqPow, oneLeMulOfOneLeOfOneLe_3, logInProof_21, L2Filtration.powIdentity_3 (L := M.Sub Unit) hM]; ring
  have n0 : radius (H.shift (-h.firstMoment)) ^ 2 = q * radius h.shiftByNegFirstMoment ^ 2 := by
    rw [← matrixEqPow, L2Filtration.matrixIdentity_33, m0, hMatrixEqPow_5, mul_zero, add_zero]
  have evalBoundInProof := matrixLeDist (H.shift (-h.firstMoment)) (subInProof_25 (ξ⁻¹ • h.shiftByNegFirstMoment) q) (subInProof_25 z.shiftByNegFirstMoment q)
  have bound : radius (H.shift (-h.firstMoment)) * dist (subInProof_25 (ξ⁻¹ • h.shiftByNegFirstMoment) q) (subInProof_25 z.shiftByNegFirstMoment q) =
      q * (dist z.shiftByNegFirstMoment (ξ⁻¹ • h.shiftByNegFirstMoment) * radius h.shiftByNegFirstMoment) := by
    refine (sq_eq_sq₀ (mul_nonneg (valueNonneg _) dist_nonneg)
      (mul_nonneg q.cast_nonneg (mul_nonneg dist_nonneg (valueNonneg _)))).1 ?_
    rw [mul_pow, n0, distIdentity_37, dist_comm]; ring
  have e₁ : conePairing (H.shift (-h.firstMoment)) (subInProof_25 (ξ⁻¹ • h.shiftByNegFirstMoment) q) = conePairing (subInProof_25 (ξ⁻¹ • h) q) (H.shift (-h.firstMoment)) := by
    rw [L2Filtration.shiftByNegFirstMoment, natAbsIdentity_9 (inv_ne_zero h0), natAbsIdentity_11, L2Filtration.matrixIdentity_26, m0, mul_zero, add_zero,
      matrixIdentity]
  have e₂ : conePairing (H.shift (-h.firstMoment)) (subInProof_25 z.shiftByNegFirstMoment q) = conePairing (subInProof_25 z q) H - h.firstMoment * (subInProof_25 z q).firstMoment := by
    rw [L2Filtration.shiftByNegFirstMoment, natAbsIdentity_11, L2Filtration.matrixIdentity_26, m0, mul_zero, add_zero, L2Filtration.matrixIdentity_33, matrixIdentity]; ring
  rw [bound, e₁, e₂, addIdentity_422] at evalBoundInProof
  rw [hMatrixEqPow_5, L2Filtration.matrixIdentity_26 (subInProof_25 0 q), mul_div_assoc] at key
  rw [le_div_iff₀ (Nat.cast_pos.2 hq)]
  linarith

end submoduleInProof_28
end BinaryForms
end ArithmeticProofFramework
