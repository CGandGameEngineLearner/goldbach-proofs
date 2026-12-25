module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.StepIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.IntSubTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) (c : TopIntSmulSubData M)

theorem topInProof_48 (y : M.F) : IdealIndRenameBindData c.z c.z' (c.valueNonnegPolynomialLe.mapFiltration y) := (c.topInProof.sEqStep _).1 fun _ => c.topIntSub _

theorem topBox_5 (y : M.F) : L2Filtration.PairingsCancelOnSteps c.z c.z' (c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ c.z') :=
  (c.topInProof.sEqStep _).2 (IdealIndRenameBindData.box c.topInProof (topInProof_48 c y) (matrixIdentitySmul (swap c).topInProof).symm)

theorem botIdentity_12 {y : M.F} {S : ℕ} (hy : IsIntegerStepWithin y S) : IsIntegerStepWithin (c.valueNonnegPolynomialLe.mapFiltration y) S :=
  ⟨fun a => congrArg (c.subInProof_27 Unit) (hy.1 a), (congrArg (c.subInProof_27 Unit) hy.2.1).trans (c.topIdentity_13 _),
    (congrArg (c.subInProof_27 Unit) hy.2.2).trans (c.botIdentity_8 _)⟩

private theorem swapLeInf {U : M.Sub Unit} (hU : L2Filtration.PairingsCancelAt c.z c.z' U) :
    FiniteMassSubmoduleSystem.rank (M := M) (detLogIff 𝔟 g c ⊓ U) ≤ FiniteMassSubmoduleSystem.rank (M := M) (𝔟.subInProof_12 g c ⊓ U) := by
  rw [← (swap c).topIntMatrixEq, swapIdentity]
  refine FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (le_inf ((swap c).monotoneInProof_13 _ inf_le_left) ?_)
  exact ((swap c).monotoneInProof_13 _ inf_le_right).trans ((swap c).sIdentity_8 (swapIff.2 hU)).le

variable {n : ℕ} {N L : ℤ}
include hg

private theorem addIdentity_545 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g n N) - FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g n (N + 1)) = 𝔟.rank := by
  rw [← addIdentityBotIdentityEq 𝔟 hg c, ← leadIdentity_2 𝔟 hg h₀ h₁, leadEqSub (infLeRightLe _ _), freeAlgebraLePow, inf_assoc,
    inf_eq_right.2 (addBound_64 (antitoneInProof_2 _) _ _), freeAlgebraLePow]

private theorem addEqMul_30 (h₀ : (c.R : ℤ) ≤ N) (D : ℕ) (h₁ : N + D + c.R ≤ n) :
    FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g n N) - FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g n (N + D)) = D * 𝔟.rank := by
  induction D with
  | zero => simp
  | succ D ih =>
    have := addIdentity_545 hg 𝔟 c (n := n) (N := N + D) (by omega) (by omega)
    rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc]
    linarith [ih (by omega)]

private theorem iteratedPreimage_5 (y : M.F) (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    FiniteMassSubmoduleSystem.rank (M := M) (freeAlgebraLePow 𝔟 (mulEqDiagonal y) g n L ⊓ subInProof (mulEqDiagonal c.z) n N) -
        FiniteMassSubmoduleSystem.rank (M := M) (freeAlgebraLePow 𝔟 (mulEqDiagonal y) g n L ⊓ subInProof (mulEqDiagonal c.z) n (N + 1)) ≤
      FiniteMassSubmoduleSystem.rank (M := M) (𝔟.subInProof_12 g c ⊓ mulEqDiagonal (c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ c.z') (L - N)) := by
  have iteratedPreimage := leadEqSub (S := freeAlgebraLePow 𝔟 (mulEqDiagonal y) g n L ⊓ subInProof (mulEqDiagonal c.z) n N) inf_le_right
  rw [inf_assoc, inf_eq_right.2 (addBound_64 (antitoneInProof_2 _) _ _)] at iteratedPreimage
  rw [← iteratedPreimage]
  refine (FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (le_inf ?_ ?_)).trans (swapLeInf 𝔟 c (topBox_5 c y _))
  · exact (leadBound (inf_le_inf_right _ inf_le_left)).trans (leadIdentity_2 𝔟 hg h₀ h₁).le
  · refine uLeV fun w hw => ?_
    obtain ⟨x, hx, rfl⟩ := (leadIff inf_le_right).1 hw
    refine Submodule.sum_mem _ fun i _ => ?_
    have box := L2Filtration.stepBoundInProof_3 (c.valueNonnegPolynomialLe.mapFiltration y) c.z' ((L - i : ℤ) : ℝ) ((-(N - i) : ℤ) : ℝ)
    rw [show ((L - i : ℤ) : ℝ) + ((-(N - i) : ℤ) : ℝ) = (L - N : ℤ) by push_cast; ring] at box
    exact hALe box (iffIffAddIff.2 ⟨addIdentityLeISupMem (primeLePow.1 hx.1.2 i) (primeLePow.1 hx.2 i), stepIdentityCastNegMem c _ _⟩)

omit hg in
private theorem ltOrGeBotLeLe {y y' : M.F} {S S' : ℕ} (hy : IsIntegerStepWithin y S) (hy' : IsIntegerStepWithin y' S') {N' : ℤ}
    (h : N' + S + S' ≤ N) : subInProof (mulEqDiagonal y) n N ≤ subInProof (mulEqDiagonal y') n N' := supportMonomialLe fun i => by
  rcases lt_or_ge (S : ℤ) (N - i) with hi | hi
  · rw [botIdentity_6 hy hi]; exact bot_le
  · rw [topIdentity_8 hy' (by omega)]; exact le_top

theorem subLeMatrix_6 {y : M.F} {S : ℕ} (hy : IsIntegerStepWithin y S) :
    𝔟.isIntegralToSubring g y - 𝔟.isIntegralToSubring g c.z ≤ conePairing (L2Filtration.ofLatticeElement (𝔟.subInProof_12 g c)) (c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ c.z') := by
  obtain ⟨D, hD⟩ : ∃ D, D = S + c.R := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = D + c.R + 1 := ⟨_, rfl⟩
  let F : ℕ → ℝ := fun i => FiniteMassSubmoduleSystem.rank (M := M) (freeAlgebraLePow 𝔟 (mulEqDiagonal y) g (2 * L) L ⊓ subInProof (mulEqDiagonal c.z) (2 * L) (L - D + i))
  have first : F 0 = FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 (mulEqDiagonal y) g (2 * L) L) :=
    congrArg FiniteMassSubmoduleSystem.rank (inf_eq_left.2 ((infLeRightLe _ _).trans (ltOrGeBotLeLe hy c.int (by omega))))
  have last : F (2 * D) = FiniteMassSubmoduleSystem.rank (freeAlgebraLePow 𝔟 (mulEqDiagonal c.z) g (2 * L) (L + D)) := by
    simp only [F, show (L : ℤ) - D + (2 * D : ℕ) = L + D by omega, freeAlgebraLePow]
    rw [inf_assoc, inf_eq_right.2 (ltOrGeBotLeLe c.int hy (by omega))]
  have addEqMin : F 0 - F (2 * D) ≤ ∑ i ∈ Finset.range (2 * D),
      FiniteMassSubmoduleSystem.rank (M := M) (𝔟.subInProof_12 g c ⊓ (c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ c.z').step (D - i)) := by
    rw [← Finset.sum_range_sub']
    refine Finset.sum_le_sum fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [stepIdentity_25 _ (m := L - (L - D + i)) (by push_cast; ring)]
    simp only [F, Nat.cast_succ, ← add_assoc]
    exact iteratedPreimage_5 hg 𝔟 c y (by omega) (by omega)
  have steps := addEqMul_30 hg 𝔟 c (n := 2 * L) (N := L) (by omega) D (by omega)
  have total := IsIntegerStepWithin.matrixEqRange_2 (hD ▸ (botIdentity_12 c hy).box c.isIntegralIff) (𝔟.subInProof_12 g c)
  rw [swapIdentityEq hg] at total
  rw [𝔟.natAbsInlBoundEq hg (hy.mono (R' := L) (by omega)), 𝔟.natAbsInlBoundEq hg (c.int.mono (R' := L) (by omega)),
    SaturatedFamily.matrixLimUnder, SaturatedFamily.matrixLimUnder, mulIdentity_300, mulIdentity_300]
  simp only [freeAlgebraLePow] at first last steps
  linarith

open MeasureTheory Filter Topology

private theorem subLeDist_31 (y y' : M.F) : 𝔟.isIntegralToSubring g y - 𝔟.isIntegralToSubring g y' ≤ √𝔟.rank * dist y y' := by
  have hr : 0 ≤ 𝔟.rank := addIdentityBotIdentityEq 𝔟 hg ⟨0, 0, 0, boxEqTop 0, IsIntegerStepWithin.aevalIff⟩ ▸ FiniteMassSubmoduleSystem.valueNonneg_5 _
  refine le_of_tendsto ((𝔟.tendstoGtMatrix_2 hg y).sub (𝔟.tendstoGtMatrix_2 hg y')) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have e : radius (L2Filtration.ofLatticeElement (𝔟.supportMemIdeal g q)) * dist (subInProof_25 y q) (subInProof_25 y' q) = √𝔟.rank * dist y y' * q := by
    refine (sq_eq_sq₀ (mul_nonneg (valueNonneg _) dist_nonneg) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, mul_pow, L2Filtration.powIdentity_5, FiniteMassSubmoduleSystem.subCardEq, 𝔟.mulIdentity_17 hg, distIdentity_37, Real.sq_sqrt hr]
    ring
  rw [← sub_div, sub_sub_sub_cancel_right, div_le_iff₀ (Nat.cast_pos.2 hq), ← e, matrixIdentity, matrixIdentity (subInProof_25 y' q)]
  exact matrixLeDist _ _ _

private theorem continuousInProof_8 : Continuous (𝔟.isIntegralToSubring g) :=
  (LipschitzWith.of_le_add_mul' √𝔟.rank fun y y' => sub_le_iff_le_add'.1 (subLeDist_31 hg 𝔟 y y')).continuous

private theorem intervalIntegrableGtNatAbs (x : M.F) :
    IntervalIntegrable (fun θ : ℝ => 𝔟.isIntegralToSubring g ((x.shift θ).discretize 1 0 one_pos)) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ h => 𝔟.stepLeOfTendstoOfTendstoLe hg fun _ => x.anti (sub_le_sub_left h _)

omit hg in
private theorem natAbsInlBound_3 (y : M.F) (A : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsIntegerStepWithin (((y.truncate A).shift θ).discretize 1 0 one_pos) (A + 1) := by
  have step : ∀ m : ℤ, (((y.truncate A).shift θ).discretize 1 0 one_pos).step m = (y.truncate A).step (m - θ) := by simp
  refine ⟨fun a => by simp, ?_, ?_⟩
  · rw [show -((A + 1 : ℕ) : ℝ) = (-(A + 1) : ℤ) by simp, step, L2Filtration.stepIdentity, ite_eq_left]
    push_cast
    linarith [hθ.1]
  · rw [show ((A + 1 : ℕ) : ℝ) + 1 = (A + 2 : ℤ) by push_cast; ring, step, L2Filtration.stepIdentity, ite_eq_right,
      ite_eq_right] <;> push_cast <;> linarith [hθ.2, (Nat.cast_nonneg A : (0 : ℝ) ≤ A)]

private theorem matrixEqConst (y : M.F) : conePairing (L2Filtration.ofLatticeElement (𝔟.subInProof_12 g c)) (c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ c.z') =
    (SaturatedFamily.const (𝔟.subInProof_12 g c)).isIntegralToSubring g (c.valueNonnegPolynomialLe.mapFiltration y) + conePairing (L2Filtration.ofLatticeElement (𝔟.subInProof_12 g c)) c.z' := by
  rw [SaturatedFamily.constEqMatrix_2 hg]
  exact IdealIndRenameBindData.matrixBound (swap c).topInProof (topInProof_48 c y).symm (IdealIndRenameBindData.symm (submonoidEndComapBound 𝔟 g c))

private theorem subLeMatrix_5 (y : M.F) (A : ℕ) :
    𝔟.isIntegralToSubring g (y.truncate A) - 𝔟.isIntegralToSubring g c.z ≤ conePairing (L2Filtration.ofLatticeElement (𝔟.subInProof_12 g c)) (c.valueNonnegPolynomialLe.mapFiltration (y.truncate A) ⊞₂ c.z') := by
  have int := intervalIntegrableGtNatAbs hg (SaturatedFamily.const (𝔟.subInProof_12 g c)) (c.valueNonnegPolynomialLe.mapFiltration (y.truncate A))
  have mean := intervalIntegral.integral_mono_on zero_le_one (intervalIntegrableGtNatAbs hg 𝔟 (y.truncate A))
    (int.add (intervalIntegrable_const (c := conePairing (L2Filtration.ofLatticeElement (𝔟.subInProof_12 g c)) c.z' + 𝔟.isIntegralToSubring g c.z))) fun θ hθ => by
      have := subLeMatrix_6 hg 𝔟 c (natAbsInlBound_3 y A hθ)
      rw [matrixEqConst hg, sub_le_iff_le_add, add_assoc] at this
      exact this
  rw [intervalIntegral.integral_add int intervalIntegrable_const, ← SaturatedFamily.natAbsIdentity_8 hg,
    ← SaturatedFamily.natAbsIdentity_8 hg, intervalIntegral.integral_const, sub_zero, one_smul] at mean
  rw [matrixEqConst hg]
  linarith

theorem subLeMatrix_2 (y : M.F) :
    𝔟.isIntegralToSubring g y - 𝔟.isIntegralToSubring g c.z ≤ conePairing (L2Filtration.ofLatticeElement (𝔟.subInProof_12 g c)) (c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ c.z') := by
  have lim : Tendsto (fun A : ℕ => y.truncate A) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_comm y] using L2Filtration.tendstoGtDist_2 y)
  have grImpl : Continuous c.valueNonnegPolynomialLe.mapFiltration :=
    (L2Filtration.lipschitzWithInProof _ (c.valueNonnegPolynomialLe.rank_app Unit) (c.valueNonnegPolynomialLe.app_top Unit)).continuous
  have right : Continuous fun y => conePairing (L2Filtration.ofLatticeElement (𝔟.subInProof_12 g c)) (c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ c.z') :=
    continuousGtMatrix.comp (continuous_const.prodMk (continuousGt.comp (grImpl.prodMk continuous_const)))
  exact le_of_tendsto_of_tendsto' ((((continuousInProof_8 hg 𝔟).tendsto y).comp lim).sub_const _)
    ((right.tendsto y).comp lim) (subLeMatrix_5 hg 𝔟 c y)

end BinaryForms.IntSubTheory
end ArithmeticProofFramework
