module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.DegIdentityTopIdentityGt
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.UnivEqProj

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

theorem matrixBound_20 (x : L2Filtration L) (S T : L) :
    conePairing (ofLatticeElement S) x + conePairing (ofLatticeElement T) x ≤ conePairing (ofLatticeElement (S ⊔ T)) x + conePairing (ofLatticeElement (S ⊓ T)) x := by
  have int := fun U => integrableGtStep U x
  simp only [stepIdentity_3]
  rw [← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  refine integral_mono ((int _).add (int _)) ((int _).add (int _)) fun a => ?_
  have h₁ := RealValuedLattice.addBound_41 (x.step a) S T
  have h₂ := RealValuedLattice.val_sup_add_val_inf S T
  simp only [inf_comm (x.step a)] at h₁
  dsimp only
  split_ifs <;> linarith

theorem distIdentity_94 (S T : L) : dist (ofLatticeElement S) (ofLatticeElement T) = √(RealValuedLattice.rankDistance S T) := by
  rw [← distIdentity_19, Real.sqrt_sq dist_nonneg]

theorem matrixTopIdentity (S T : L) (x : L2Filtration L) :
    |conePairing (ofLatticeElement S) x - conePairing (ofLatticeElement T) x| ≤ radius x * √(RealValuedLattice.rankDistance S T) := by
  rw [matrixIdentity _ x, matrixIdentity _ x, ← distIdentity_94]
  exact matrixLeDist_2 x _ _

private theorem stepBoundInProof_14 (S : L) {x y : L2Filtration L} (h : x ≤ y) (a : ℝ) :
    val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤ val (S ⊓ y.step a) - if a ≤ 0 then val S else 0 :=
  sub_le_sub_right (strictMonotoneLe (inf_le_inf_left S (h a))) _

theorem matrixBound_49 (S : L) {x y : L2Filtration L} (h : x ≤ y) : conePairing (ofLatticeElement S) x ≤ conePairing (ofLatticeElement S) y := by
  rw [stepIdentity_3, stepIdentity_3]
  exact integral_mono (integrableGtStep S x) (integrableGtStep S y) (stepBoundInProof_14 S h)

theorem xEqY_7 {x y : L2Filtration L} (h : x ≤ y) (hm : y.firstMoment ≤ x.firstMoment) : x = y := by
  rw [← topIdentity_3, ← topIdentity_3, stepIdentity_3, stepIdentity_3] at hm
  have ae := fEqVolume (integrableGtStep ⊤ x) (integrableGtStep ⊤ y)
    (.of_forall (stepBoundInProof_14 ⊤ h)) hm
  refine xEqY_3 (Measure.dense_of_ae ae) fun a ha => RealValuedLattice.aEqB_3 (h a) ?_
  have : val (⊤ ⊓ x.step a) = val (⊤ ⊓ y.step a) := sub_left_injective ha
  simpa only [top_inf_eq] using this.ge

private theorem sLeStep_9 (x : L2Filtration L) (S : L) : conePairing (ofLatticeElement S) x ≤ conePairing (ofLatticeElement (x.step 0)) x ∧
    (conePairing (ofLatticeElement (x.step 0)) x ≤ conePairing (ofLatticeElement S) x → S ≤ x.step 0) := by
  have int := fun U => integrableGtStep U x
  have low : ∀ a ≤ 0, x.step 0 ⊓ x.step a = x.step 0 := fun a ha => inf_eq_left.2 (x.anti ha)
  have le : ∀ a, val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤
      val (x.step 0 ⊓ x.step a) - if a ≤ 0 then val (x.step 0) else 0 := fun a => by
    split_ifs with ha
    · rw [low a ha, sub_self]
      exact sub_nonpos.2 (strictMonotoneLe inf_le_left)
    · rw [inf_eq_right.2 (x.anti (not_le.1 ha).le)]
      exact sub_le_sub_right (strictMonotoneLe inf_le_right) _
  simp only [stepIdentity_3]
  refine ⟨integral_mono (int _) (int _) le, fun h => ?_⟩
  have ae := fEqVolume (int _) (int _) (.of_forall le) h
  rw [x.left]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨c, hc, hbc, hc₀⟩ := (Measure.dense_of_ae ae).exists_between (mem_Iio.1 hb)
  have e : val (S ⊓ x.step c) - val S = 0 := by simpa [hc₀.le, low c hc₀.le] using hc
  exact (RealValuedLattice.aLeB (by rw [RealValuedLattice.rel]; linarith)).trans (x.anti hbc.le)

theorem sLeStep_2 (x : L2Filtration L) (a : ℝ) (S : L) :
    conePairing (ofLatticeElement S) x - a * val S ≤ conePairing (ofLatticeElement (x.step a)) x - a * val (x.step a) ∧
    (conePairing (ofLatticeElement (x.step a)) x - a * val (x.step a) ≤ conePairing (ofLatticeElement S) x - a * val S → S ≤ x.step a) := by
  simpa only [matrixIdentity_26, matrixIdentityEq, natAbsEqStep, zero_sub, neg_neg, neg_mul, ← sub_eq_add_neg] using
    sLeStep_9 (x.shift (-a)) S

theorem maxBound_4 {x y : L2Filtration L} (h : ∀ a, 0 ≤ conePairing (ofLatticeElement (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.rankMeasure ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).rankMeasure := by
  have revInProof : Integrable (fun p : ℝ × ℝ => max (p.1 - c) 0) (jointRankMeasure x y) :=
    ((integrableGt_2 x y).sub (integrable_const c)).pos_part
  have hIntegrableEqInt : Integrable (fun p : ℝ × ℝ => if c ≤ p.1 then p.2 else 0) (jointRankMeasure x y) :=
    ((integrableGtMeasure_2 x y).indicator (measurableSet_le (f := fun _ => c) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  have rangeInt : Integrable (fun p : ℝ × ℝ => max (p.1 + p.2 - c) 0) (jointRankMeasure x y) :=
    (((integrableGt_2 x y).add (integrableGtMeasure_2 x y)).sub (integrable_const c)).pos_part
  rw [measureIdentity_9, ← map_fst_jointRankMeasure x y, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  refine (le_add_of_nonneg_right (h c)).trans ?_
  rw [matrixEqMeasure_2, ← integral_add revInProof hIntegrableEqInt]
  refine integral_mono (revInProof.add hIntegrableEqInt) rangeInt fun p => ?_
  dsimp only
  split_ifs with hp
  · rw [max_eq_left (sub_nonneg.2 hp)]
    exact le_max_of_le_left (by linarith)
  · rw [max_eq_right (sub_nonpos.2 (not_le.1 hp).le), add_zero]
    exact le_max_right _ _

end ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
