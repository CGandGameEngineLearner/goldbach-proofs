module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.SMembership
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.GaussianRealSub
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.MatrixZMod
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.InrBoundLeSum

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ToRealLeOfLeOfRealLeInfTheory
open ClosedSubmoduleSystem SubmoduleSystem.Sub

variable {T : ClosedSubmoduleSystem} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem submoduleSystemSubMem : T.o ∈ T.C Unit := SubmoduleSystem.Sub.nIdentity T.o ▸ hSSIdentityMem

omit [Fintype ρ] in
theorem matrixMulApply_3 [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : GaussianRealCondition v) : ValuationSubringFintyCondition v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hc]

theorem scalarColumnImageIdentity_2 (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (hU : U ∈ T.C Unit) :
    T.scale t (U.columnImage v) = (T.scale t U).columnImage v := mapMatrixEqUnits t _ hU

theorem inrBoundInclusion (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') : T.inrBound S ≤ T.inrBound S' :=
  inrBoundBound_2 hS (inrBoundBound hS' ho).1 (le.trans (inrBoundBound hS' ho).2.1)

theorem inrBoundEqS_2 (h : T.IsPure S) : T.inrBound S = S := le_antisymm (inrBoundBound_2 h.1 h le_rfl) (inrBoundBound h.1 h.2.1).2.1

theorem inrBoundBound_5 (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) {φ : ℝ} (hφ : 0 < φ) :
    T.normLeN S φ / φ ≤ T.localRank (T.inrBound S) := by
  obtain ⟨pure, le, -⟩ := inrBoundBound hS ho
  rw [div_le_iff₀' hφ, ← (mulIdentity_63 pure.1 pure.2.1).1 pure φ hφ.le]
  exact SubalgebraIsFractionRingCondition.eNNRealToRealMonoLe pure.2.1 le hφ.le

theorem cardBound_22 (ho : S ≤ T.o.pow ρ) : T.localRank S ≤ Fintype.card ρ :=
  (SubalgebraIsFractionRingCondition.eNNRealToRealMonoLe le_rfl ho zero_le_one).trans_eq cardIdentity_5.2

variable {v : Matrix ρ κ ℤ} {U : κ → T.Sub Unit} (hU : ∀ i, T.IsPure (U i))
include hU

theorem submoduleSystemSubLe_4 : isUnitGtElim v U ≤ T.o.pow ρ := AntitoneIoiTheory.supLeLe v fun i => (hU i).2.1.trans (SubmoduleSystem.Sub.nIdentity _).le

theorem inrBoundLeSum_2 : T.localRank (T.inrBound (isUnitGtElim v U)) ≤ ∑ i, T.localRank (U i) := by
  have h := AntitoneIoiTheory.inrBoundLeSum v hU (fun _ => subEqZero_3.1) fun _ => bot_le
  have e : isUnitGtElim v (fun _ => (⊥ : T.Sub Unit)) = ⊥ :=
    le_bot_iff.1 ((AntitoneIoiTheory.supLeLe v fun _ => le_rfl).trans SubmoduleSystem.Sub.subEqBot_8.le)
  simpa only [e, inrBoundEqS_2 subEqZero_3.1, subEqZero_3.2, sub_zero] using h

theorem sumBound_65 [DecidableEq ρ] {c : ρ → κ} (hc : ∀ j j', v j' (c j) = if j' = j then 1 else 0) {φ : ℝ}
    (hφ : 0 < φ) : ∑ j, T.localRank (U (c j)) ≤ T.normLeN (isUnitGtElim v U) φ / φ := by
  have nonneg : ∀ i, 0 ≤ φ * (1 - T.localRank (U i)) := fun i =>
    mul_nonneg hφ.le (sub_nonneg.2 (by simpa using cardBound_22 (hU i).2.1))
  have subInProof : T.rel (T.o.pow ρ) (T.subInProof φ (isUnitGtElim v U)) ≤ ENNReal.ofReal (∑ j, φ * (1 - T.localRank (U (c j)))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => nonneg _, ← matrixIdentity_133]
    refine (AntitoneIoiTheory.relBound_22 T.toMeasuredSubmoduleSystem 1 _ (V := fun j => T.subInProof φ (U (c j))) fun j => ?_).trans
      (Finset.sum_le_sum fun j _ => ?_)
    · simp only [ClosedSubmoduleSystem.subInProof, univIdentitySupIdentityEq φ submoduleSystemSubMem, SubmoduleSystem.Sub.nIdentity]
      refine (SubmoduleSystem.Sub.subDirectSumSubmodules _ _ _).trans_le (sup_le_sup ?_ (AntitoneIoiTheory.scalarColumnImageBound _ _))
      simpa only [hc, Matrix.one_apply, columnImage] using AntitoneIoiTheory.scalarColumnImageBound_2 v U (c j)
    · have h := cardIdentity_5.1.relLeENNReal_2 (hU (c j)) hφ.le
      rwa [inf_eq_right.2 (hU _).2.1, cardIdentity_5.2, SubmoduleSystem.Sub.nIdentity, Fintype.card_unit, Nat.cast_one] at h
  have split := SubalgebraIsFractionRingCondition.relIdentity_18 (submoduleSystemSubLe_4 (v := v) hU) φ
  rw [SubalgebraIsFractionRingCondition.relEqENNReal_13 hφ.le, ← SubalgebraIsFractionRingCondition.eNNRealIdentity_3 (submoduleSystemSubLe_4 hU) hφ.le] at split
  have real := split.le.trans (add_le_add subInProof le_rfl)
  rw [← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => nonneg _) (SubalgebraIsFractionRingCondition.valueNonneg_34 _ _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (Finset.sum_nonneg fun j _ => nonneg _) (SubalgebraIsFractionRingCondition.valueNonneg_34 _ _)),
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_one] at real
  rw [le_div_iff₀' hφ]
  linarith

omit hU in
theorem scalarColumnImageLeS {A : ℝ → T.Sub Unit} (hA : ∀ b, A b ∈ T.C Unit) {U : T.Sub Unit}
    (h : T.SubSubConditionCondition (Set.range fun b => T.scale (-b) (A b)) U) (w : ρ → ℤ) (hS : S ∈ T.C ρ)
    (le : ∀ b, T.scale (-b) ((A b).columnImage w) ≤ S) : U.columnImage w ≤ S := by
  refine comapSubmoduleIff.2 ((h.2.2 _ (T.inf_comap_mem_C _ U h.1 S hS) (Set.forall_mem_range.2 fun b => ?_)).trans inf_le_right)
  exact le_inf (h.2.1 _ ⟨b, rfl⟩) (comapSubmoduleIff.1 ((scalarColumnImageIdentity_2 (-b) w (hA b)).ge.trans (le b)))

end ArithmeticProofFramework.ToRealLeOfLeOfRealLeInfTheory
