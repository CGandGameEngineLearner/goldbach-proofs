module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.OnePointInfty

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
open RadialMetricAction IsCompleteCAT0 BinaryForms PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {A B C A' B' G L Y : PointHyperplaneModel a}

theorem xIdentitySmul (h : Compatible A B) (s : ℝ≥0) : Compatible (s • A) B := by
  simpa only [PointHyperplaneModel.xIdentity_5] using h.smul s 1

theorem boxCondition (h : Compatible A B) (s : ℝ≥0) : Compatible A (s • B) := by
  simpa only [PointHyperplaneModel.xIdentity_5] using h.smul 1 s

theorem aIdentity_27 {s : ℝ≥0} (hs : s ≠ 0) (A : PointHyperplaneModel a) : s⁻¹ • s • A = A := by
  rw [PointHyperplaneModel.mulIdentity_29, inv_mul_cancel₀ hs, PointHyperplaneModel.xIdentity_5]

theorem aIdentity_36 {s : ℝ≥0} (hs : s ≠ 0) (A : PointHyperplaneModel a) : s • s⁻¹ • A = A := by
  rw [PointHyperplaneModel.mulIdentity_29, mul_inv_cancel₀ hs, PointHyperplaneModel.xIdentity_5]

theorem aIdentity_41 {s : ℝ≥0} (hs : s ≠ 0) (h : Compatible (s • A) B) : Compatible A B := by
  simpa only [aIdentity_27 hs] using xIdentitySmul h s⁻¹

theorem hCInProof_4 (h : IsBoxSum A B C) : Compatible C A := h.topBoxCondition A.topConstSmul h.1.symm

theorem hCInProof (h : IsBoxSum A B C) : Compatible C B := h.topBoxCondition h.1 B.topConstSmul

theorem hCInProof_2 (h : IsBoxSum A B C) : Le A C := ⟨B, h⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

theorem mulIdentityPowEqZeroIff {c : ℝ≥0} (h : Le G (c • L)) : Compatible G L := by
  by_cases hc : c = 0
  · subst hc
    have h₁ : pairing G G ≤ 0 := by
      simpa [mulIdentity_49] using h.leAddOfNonnegRightValueNonnegLe G.topConstSmul h.topBoxCondition.symm
    have h₂ : radius (G.f 0) = 0 := by
      rw [tendstoGtAtTop_9] at h₁
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _))
    have h₃ : radius (G.h 0) = 0 := by rw [G.matrixEqMatrixEq (eventuallyGtAtTopMono 0), h₂]
    refine (L.topConstSmul.smul 0 1).congr ⟨?_, ?_⟩ ⟨by simp, by simp⟩
    · rw [iffDistEqZeroDistIdentity.1 h₂]; simp
    · rw [iffDistEqZeroDistIdentity.1 h₃]; simp
  · exact (aIdentity_41 hc h.topBoxCondition.symm).symm

theorem submonoidEqSub (h : Le A B) (hA : Compatible A Y) (hB : Compatible B Y) : submonoidInProof_7 B A Y = (pairing B Y - pairing A Y) / 2 := by
  obtain ⟨D, hD⟩ := h
  have hPowEqLtTwoPowSelf_2 : Compatible D Y := hD.topBoxCondition_2 hA hB
  rw [submonoidIdentity_2 hD hPowEqLtTwoPowSelf_2, hD.tendstoGtAtTop_4 hA hPowEqLtTwoPowSelf_2]
  ring

theorem submonoidEqMul_2 (h : Compatible L Y) (s t : ℝ≥0) : submonoidInProof_7 (s • L) (t • L) Y = |(s : ℝ) - t| * pairing L Y / 2 := by
  wlog hst : t ≤ s generalizing s t
  · rw [submonoidIdentity, this t s (le_of_not_ge hst), abs_sub_comm]
  rw [submonoidEqSub (actSmul L hst) (xIdentitySmul h t) (xIdentitySmul h s), mulIdentity_49, mulIdentity_49,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst))]
  ring

theorem submonoidIdentity_4 (s : ℝ≥0) (A B Y : PointHyperplaneModel a) : submonoidInProof_7 (s • A) (s • B) Y = s * submonoidInProof_7 A B Y := by
  simpa only [PointHyperplaneModel.xIdentity_5, NNReal.coe_one, mul_one] using submonoidIdentity_6 s 1 A B Y

theorem submonoidIdentity_5 (t : ℝ≥0) (A B Y : PointHyperplaneModel a) : submonoidInProof_7 A B (t • Y) = t * submonoidInProof_7 A B Y := by
  simpa only [PointHyperplaneModel.xIdentity_5, NNReal.coe_one, one_mul] using submonoidIdentity_6 1 t A B Y

theorem submonoidBound_2 (hAB : Compatible A B) (hBC : Compatible B C) (hAC : Compatible A C) (Y : PointHyperplaneModel a) :
    submonoidInProof_7 A C Y ≤ submonoidInProof_7 A B Y + submonoidInProof_7 B C Y := by
  rw [← submonoidIdentity_3 (boxConditionBox hAB) (boxConditionBox hBC.symm) hAC]
  exact submonoidBound (boxConditionBox hAB) (boxConditionBox hBC.symm).symm hAB hAC B.topConstSmul hBC Y

theorem eNNRealBound (hA : IsBoxSum A C A') (hB : IsBoxSum B C B') (h : Le A B) : Le A' B' := by
  have hAB := h.topBoxCondition
  have hA' : Compatible A A' := (hCInProof_4 hA).symm
  have hB' : Compatible B A' := (hA.topBoxCondition hAB hB.1.symm).symm
  have hC' : Compatible C A' := (hCInProof hA).symm
  refine setoidConditionEqOrNe (hB.topBoxCondition hB' hC').symm ?_
  rw [submonoidIdentity_3 hB hA hAB.symm, submonoidEqSub h hA' hB', hB.tendstoGtAtTop_4 hB' hC', hA.tendstoGtAtTop_4 hA' hC']
  linarith

theorem hcAlgebraMapLe (hA : IsBoxSum A C A') (hB : IsBoxSum B C B') (hAB : Compatible A B) (h : Le A' B') : Le A B := by
  have hC : Compatible C A := hA.1.symm
  refine setoidConditionEqOrNe hAB ?_
  rw [← submonoidIdentity_3 hB hA hAB.symm, submonoidEqSub h (hCInProof_4 hA) (hB.topBoxCondition hAB.symm hC), hB.tendstoGtAtTop_4 hAB.symm hC,
    hA.tendstoGtAtTop_4 A.topConstSmul hC]
  linarith

theorem linar (hCoeffMemL : Le A L) (hAB : Compatible A B) (hB : Compatible B L)
    (h : submonoidInProof_7 B A L ≤ (pairing B L - pairing A L) / 2) : Le A B := by
  have hA := hCoeffMemL.topBoxCondition
  obtain ⟨D, hD⟩ := hCoeffMemL
  have hBD : Compatible B D := (hD.topBoxCondition_2 hAB hB.symm).symm
  have hDL : Compatible D L := (hCInProof hD).symm
  refine hcAlgebraMapLe hD (boxConditionBox hBD) hAB (setoidConditionEqOrNe ((boxConditionBox hBD).topBoxCondition hB hDL).symm ?_)
  rw [submonoidIdentity_3 (boxConditionBox hBD) hD hAB.symm, (boxConditionBox hBD).tendstoGtAtTop_4 hB hDL]
  linarith [hD.tendstoGtAtTop_4 hA hDL]

end ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
