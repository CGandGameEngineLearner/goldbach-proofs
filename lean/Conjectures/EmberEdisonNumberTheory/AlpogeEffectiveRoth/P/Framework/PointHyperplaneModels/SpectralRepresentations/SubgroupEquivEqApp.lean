module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.MeasureSubgroupEquivCondition

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}

theorem eqvInProof_32 {X Y Y' Z : PointHyperplaneModel a} (h : IsBoxSum X Y Z) (h' : IsBoxSum X Y' Z) : Eqv Y Y' :=
  ⟨h.differentiableGtEval.1.trans h'.differentiableGtEval.1.symm, h.differentiableGtEval.2.trans h'.differentiableGtEval.2.symm⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] (hM : M.mass = 1)
include hM
theorem boxConditionHVEq {P R R' V V' : PointHyperplaneModel a} (hP : P.IsStarExtremal) (hR : R.IsStarExtremal) (hV : IsBoxSum P V R)
    (hV' : IsBoxSum P V' R') (h : Le R R') (h' : Le R' ((p : ℝ≥0) • P)) : pairing V V' = pairing V V := by
  have commuteMatrix := (boxCondition_8 hV).symm
  have hEqvIdentity_8 := eqvInProof_22 hV
  have hBoxConditionIdentity : Compatible R' V := (hV.topBoxCondition_2 (boxCondition_8 hV').symm h.topBoxCondition).symm
  have h₁ := h.leAddOfNonnegRightValueNonnegLe hEqvIdentity_8 hBoxConditionIdentity
  have h₂ := h'.leAddOfNonnegRightValueNonnegLe hBoxConditionIdentity (xIdentitySmul hV.1 _)
  have h₃ := addBound_180 hM hP hR commuteMatrix
  have h₄ := addIdentity_161 hV (topConstSmul P) hV.1.symm
  have h₅ := hV.tendstoGtAtTop_4 commuteMatrix hEqvIdentity_8.symm
  have h₆ := hV.tendstoGtAtTop_4 hV.1 (topConstSmul V)
  have h₇ := hV'.tendstoGtAtTop_4 hV.1 (hV'.topBoxCondition_2 hV.1 hBoxConditionIdentity)
  rw [mulIdentity_49, NNReal.coe_natCast] at h₂
  rw [matrixIdentityEq_4 V R] at h₅
  rw [matrixIdentityEq_4 V V']
  rw [h₅, h₄] at h₃
  linarith

theorem subgroupEquivEqApp {X P₀ : PointHyperplaneModel a} {lo : ℝ} {D : Set ℝ} (Q : ℝ → PointHyperplaneModel a) (hP : P₀.IsStarExtremal)
    (compatInProof : Compatible P₀ X) (base : ∀ t ∈ D, Compatible (Q t) X) (compat : ∀ s ∈ D, ∀ t ∈ D, Compatible (Q s) (Q t))
    (placeInProof : ∀ t ∈ D, (Q t).IsStarExtremal) (ge : ∀ t ∈ D, Le P₀ (Q t)) (le : ∀ t ∈ D, Le (Q t) ((p : ℝ≥0) • P₀))
    (mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (Q s) (Q t)) (bot : ∀ t ∈ D, t < lo → Q t = P₀)
    (top : ∀ t ∈ D, p * lo ≤ t → Q t = (p : ℝ≥0) • P₀)
    (lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t))
    (upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)) : Nonempty (MeasureSubgroupEquivCondition X P₀ lo D) := by
  have hex : ∀ t, ∃ V, t ∈ D → IsBoxSum P₀ V (Q t) := fun t => by
    by_cases h : t ∈ D
    · exact (ge t h).imp fun V hV _ => hV
    · exact ⟨P₀, fun h' => absurd h' h⟩
  choose V hV using hex
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : (p : ℝ≥0) - 1 ≠ 0 := (tsub_pos_of_lt hp).ne'
  have hCompat_5 : ∀ s ∈ D, ∀ t ∈ D, Compatible (V s) (Q t) := fun s hs t ht =>
    (hV s hs).topBoxCondition_2 (ge t ht).topBoxCondition (compat s hs t ht)
  exact ⟨{
    E := fun t => ((p : ℝ≥0) - 1)⁻¹ • V t
    Q := Q
    compatInProof := compatInProof
    base := fun t ht => xIdentitySmul ((hV t ht).topBoxCondition_2 compatInProof (base t ht)) _
    hMem_14 := fun t ht => xIdentitySmul (hV t ht).1.symm _
    compat := fun s hs t ht => ((hV t ht).topBoxCondition_2 (hV s hs).1 (hCompat_5 s hs t ht).symm).symm.smul _ _
    mono := fun s hs t ht h => by
      obtain ⟨W, hW⟩ := mono s hs t ht h
      exact Le.smul ⟨W, boxCondition_7 (hV s hs) (hV t ht) hW⟩ _
    supportIdentity := fun s hs t ht h => by
      simp only [mulIdentity_49, mulIdentity_86]
      rw [boxConditionHVEq hM hP (placeInProof s hs) (hV s hs) (hV t ht) (mono s hs t ht h) (le t ht)]
    bot := fun t ht h => by
      have h₁ := eqvInProof_32 (bot t ht h ▸ hV t ht) (boxConditionGe (topConstSmul P₀))
      simp [mulIdentity_49, mulIdentity_86, eqvEqvEq h₁ h₁]
    top := fun t ht h => by
      have h₀ := boxCondition_3 P₀ 1 ((p : ℝ≥0) - 1)
      rw [PointHyperplaneModel.xIdentity_5, add_tsub_cancel_of_le hp.le] at h₀
      have h₁ := eqvSmul (eqvInProof_32 (top t ht h ▸ hV t ht) h₀) ((p : ℝ≥0) - 1)⁻¹
      rwa [PointHyperplaneModel.mulIdentity_29, inv_mul_cancel₀ hc, PointHyperplaneModel.xIdentity_5] at h₁
    sum := fun t ht => by
      rw [PointHyperplaneModel.mulIdentity_29, mul_inv_cancel₀ hc, PointHyperplaneModel.xIdentity_5]
      exact hV t ht
    lower := lower
    upper := upper }⟩

end ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
