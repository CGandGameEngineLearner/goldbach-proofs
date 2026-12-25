module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.TilesLex
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointStep

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {I : Type} [Fintype I]

theorem SubalgebraEndIdemSupportIdentityData_3.subCardBound_2 (F : SubalgebraEndIdemSupportIdentityData_3 M I) {x h w₀ w w' c' : I → ℤ} {Y : M.Sub Unit} (hY : F.finrankIdentityLowRange h Y) {s : Finset ℤ}
    (hs : ∀ k, (-x) k ∈ s) (hc' : ∀ k l, x k = x l → (c' k ≤ c' l ↔ w' k ≤ w' l)) {B B₀ : Set I}
    (H : ∀ k ∉ B, ∀ l, h l = h k → w' l ≤ w' k → w l ≤ w k)
    (H₀ : ∀ k ∉ B₀, ∀ l, h l = h k → w l ≤ w k → w₀ l ≤ w₀ k) :
    RealValuedLattice.rankDistance (F.grImpl (-x) (F.grImpl w' Y)) (F.grImpl c' (F.grImpl (-x) (F.grImpl w Y))) ≤ 4 * val (F.E B) +
      2 * (subCard (fun n => F.E {k | n ≤ (-x) k}) s (F.grImpl (-x) (F.grImpl w' Y)) -
        subCard (fun n => F.E {k | n ≤ (-x) k}) s (F.grImpl (-x) (F.grImpl w₀ Y)) +
        s.card * (4 * val (F.E B)) + s.card * (4 * val (F.E B₀))) := by
  have isOpenMemTarget := SubalgebraEndIdemSupportIdentityData_3.mulBoundInProof_95 hY H
  have distLeMul_2 := SubalgebraEndIdemSupportIdentityData_3.mulBoundInProof_95 hY H₀
  have card : (0 : ℝ) ≤ s.card := s.card.cast_nonneg
  have h₁ := (F.subBoundSubLe (-x) _ _).trans isOpenMemTarget
  have h₂ := F.subCardBound_3 (-x) w' (F.grImpl w Y) s hs
  have h₃ := (subCardLeCard (fun n => F.E {k | n ≤ (-x) k}) s _ _).trans (mul_le_mul_of_nonneg_left isOpenMemTarget card)
  have h₄ := (subCardLeCard (fun n => F.E {k | n ≤ (-x) k}) s _ _).trans (mul_le_mul_of_nonneg_left distLeMul_2 card)
  have h₅ := F.subCardBound w (F.grImpl w₀ Y) s fun n => {k | n ≤ (-x) k}
  rw [SubalgebraEndIdemSupportIdentityData_3.tBoundHzEq (F.tBoundComap x _) hc', F.subCardIdentity, F.subCardIdentity]
  rw [RealValuedLattice.supCommInfCommEq] at h₁
  linarith [RealValuedLattice.relBound_4 (F.grImpl (-x) (F.grImpl w' Y)) (F.grImpl (-x) (F.grImpl w' (F.grImpl w Y)))
    (F.grImpl w' (F.grImpl (-x) (F.grImpl w Y)))]

variable (K) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
def powPosOut_4 (i : ℕ) : Frobenius K :=
  ⟨p ^ i, pow_pos (Fact.out : p.Prime).pos i, iterateFrobeniusEquiv K p i, fun _ => rfl, fun s => by
    rw [sub_pow_char_pow, ← Polynomial.C_pow]; rfl⟩
variable {K}
theorem valuationBoundIdentity_37 (f i : ℕ) (s : OnePoint K) :
    (powPosOut_4 K p i).up 1 ((Frobenius.ofPerfectRing K p).down (f + i) s) = (Frobenius.ofPerfectRing K p).down f s := by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe a =>
    refine congrArg OnePoint.some ?_
    rw [add_comm, Function.iterate_add_apply, Function.iterate_one]
    exact (iterate_frobenius p i _).symm.trans
      (Function.RightInverse.iterate (frobeniusEquiv K p).apply_symm_apply i _)
theorem valuationBoundIdentity_36 (f : ℕ) : (Frobenius.ofPerfectRing K p).down f (0 : K) = (0 : K) :=
  congrArg OnePoint.some (iterate_map_zero _ f)
theorem onePointIterateMapZeroEq (i : ℕ) : (powPosOut_4 K p i).up 1 (0 : K) = (0 : K) :=
  congrArg OnePoint.some (iterate_map_zero _ 1)

variable [Infinite K]
theorem submonoidEndEqPull (f i : ℕ) {X : SaturatedFamily M} (hX : X.HasFiniteDegree) (c : BinaryForms.TopIntSmulSubData M) :
    submonoidEnd_2.submonoidEndSub (f + i) (0 : K) c (submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX) = (X.pull (powPosOut_4 K p i)).subInProof_12 (toZeroMatrix (0 : K)) c := by
  have det : (toZeroMatrix ((0 : K) : OnePoint K)).det ≠ 0 := by rw [matrixEqOne_2]; exact one_ne_zero
  have hX' : (X.pull (powPosOut_4 K p i)).HasFiniteDegree := (X.pullIdentity_2 _).2.1.2 hX
  have e : submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX = submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) (f + i + 0) _ hX' := submonoidEnd_2.ext fun s => by
    change X.fiber _ = (X.pull (powPosOut_4 K p i)).fiber _
    rw [SaturatedFamily.pullIdentity_3 _ _ _ (valueNeZero_4 _), ← Frobenius.supportMonomialEq_2, add_zero, valuationBoundIdentity_37]
  rw [e, submonoidEnd_2.genEqSmul, valuationBoundIdentity_36]
  exact SaturatedFamily.submonoidEndIsomorphicEq det _ c det (one_smul K _).symm _ 0 (by simp [TopIntSmulSubData.smul]) (by simp [TopIntSmulSubData.smul])
theorem SubalgebraEndIdemSupportIdentityData_3.submonoidEndIdentity_5 {F : SubalgebraEndIdemSupportIdentityData_3 M I} {x w : I → ℤ} {R : ℕ} (hx : ∀ k, |x k| ≤ R) (f i : ℕ) {X : SaturatedFamily M}
    (hX : X.HasFiniteDegree) (hw : ∀ k, 0 ≤ w k ∧ w k < (p ^ i : ℕ)) {c : BinaryForms.TopIntSmulSubData M}
    (hc : F.InlCondition c fun k => (p ^ i : ℕ) * x k + w k) : submonoidEnd_2.submonoidEndSub (f + i) (0 : K) c (submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX) =
      F.grImpl (-x) (F.grImpl w (F.subInProof_91 x R (X.supportMemIdeal (toZeroMatrix (0 : K)) _))) := by
  rw [submonoidEndEqPull, SubalgebraEndIdemSupportIdentityData_3.pullIdentity_4 hx X (powPosOut_4 K p i) _ hw hc, onePointIterateMapZeroEq]
end ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
