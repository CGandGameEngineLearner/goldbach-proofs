module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StabSpecialLinearGroup
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StabGeIffLe

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction Matrix
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem onePointInfty_7 : (specialLinearGroup_4 (K := K) OnePoint.infty).1 = !![0, -1; 1, 0] := rfl

theorem onePointIdentity_45 (a : K) : (specialLinearGroup_4 (a : OnePoint K)).1 = !![1, 0; a, 1] := rfl

theorem onePointInfty_6 : specialLinearGroup_4 (K := K) OnePoint.infty = addLeMax_2 specialLinearGroup_3 specialLinearGroup 1 := by
  refine Subtype.ext ?_
  simp only [onePointInfty_7, addLeMax_2, Matrix.SpecialLinearGroup.coe_mul]
  simp [specialLinearGroup_3, specialLinearGroup]

theorem matrixIdentityEqZero (g : SpecialLinearGroup (Fin 2) K) : ((specialLinearGroup_4 (matrixIdentity_3 (g 0 0) (g 1 0)))⁻¹ * g) 1 0 = 0 := by
  unfold matrixIdentity_3
  split_ifs with h <;>
    simp [onePointInfty_7, onePointIdentity_45, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h]

theorem matrixIdentityIdentity_7 {s s' : OnePoint K} (h : s ≠ s') :
    ∃ g : SpecialLinearGroup (Fin 2) K, matrixIdentity_3 (g 0 0) (g 1 0) = s ∧ matrixIdentity_3 (g 0 1) (g 1 1) = s' := by
  induction s using OnePoint.rec with
  | infty =>
    induction s' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b => exact ⟨⟨!![0, -1; 1, -b], by simp [det_fin_two]⟩, by simp [matrixIdentity_3], by simp [matrixIdentity_3]⟩
  | coe a =>
    induction s' using OnePoint.rec with
    | infty => exact ⟨specialLinearGroup_3 a, by simp [matrixIdentity_3, specialLinearGroup_3], by simp [matrixIdentity_3, specialLinearGroup_3]⟩
    | coe b =>
      have hab : b - a ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      refine ⟨⟨!![1, (b - a)⁻¹; a, (b - a)⁻¹ * b], ?_⟩, by simp [matrixIdentity_3], ?_⟩
      · rw [det_fin_two_of]
        field_simp
      · simp [matrixIdentity_3, hab, mul_right_comm _ b]

theorem valueEqZero_562 (u : M.toSubmoduleSystem.subalgebraEndˣ) : subalgebraEndStep u (0 : M.F) = 0 := xIdentity_29 fun a => by
  rw [L2Filtration.stepEqBot]
  split_ifs
  exacts [Stab.top _, Stab.numberFieldEqOne _]

theorem xIdentityExactsEq {u : M.toSubmoduleSystem.subalgebraEndˣ} {T : M.Sub Unit} (h : Stab u.1 T) : subalgebraEndStep u (L2Filtration.ofLatticeElement T) = L2Filtration.ofLatticeElement T :=
  xIdentity_29 fun a => by
    rw [L2Filtration.stepEqBot_2]
    split_ifs
    exacts [Stab.top _, h, Stab.numberFieldEqOne _]

theorem stabInProof_18 (u : M.toSubmoduleSystem.subalgebraEndˣ) {x x' : M.F} (h : L2Filtration.IsOpposite x x') : L2Filtration.IsOpposite (subalgebraEndStep u x) (subalgebraEndStep u x') := by
  rw [L2Filtration.IsOpposite, ← subalgebraEndMatrixEq_2, h, valueEqZero_562]

theorem matrixIdentity_358 {u : M.toSubmoduleSystem.subalgebraEndˣ} {x x' : M.F} {T : M.Sub Unit} (hT : Stab u.1 T)
    (h : L2Filtration.PairingsCancelAt x x' T) : L2Filtration.PairingsCancelAt (subalgebraEndStep u x) (subalgebraEndStep u x') T := by
  rwa [L2Filtration.PairingsCancelAt, ← xIdentityExactsEq hT, matrixIdentity_219, matrixIdentity_219]
end ArithmeticProofFramework.ResidueGeometry
