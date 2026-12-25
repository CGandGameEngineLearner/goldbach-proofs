module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.Submodule
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.AlgebraMapLeMul
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.CenterInvariant2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.PolynomialMapAlgHom

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

theorem existsPrimeCharP : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K]
    [CharP K p] (r T : ℕ), r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ submoduleInProof_14 p K m r l T s₀ := by
  obtain ⟨c, hc⟩ := WittVectorDegrees.existsPrimeCharP 2 3
  refine ⟨c + 2, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ K _ _ _ r T hr hT => ?_⟩
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (XNeZeroWeightTheory.matrixInProof_227 (WittVector p K))
  obtain ⟨Q, rfl⟩ := XNeZeroWeightTheory.elimInrIffLab hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hT0Impl : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), pMemSubmodule.2 ⟨fun i => depIffSupport.2 fun a ha => ?_, ?_⟩⟩
  ·
    have hupImpl := hP.up 0 i
    rw [show XNeZeroWeightTheory.matrixInProof_227 (WittVector p K) 0 = 1 from rfl, WittVectorDegrees.arithmeticActionEqEval, WittVectorDegrees.depEqQ] at hupImpl
    have hinj : Function.Injective fun v : elimInr (depInProof 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hupImpl _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [XNeZeroWeightTheory.finsuppIdentity_14, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  ·
    intro v e he torsionPoints_2
    refine submoduleIffSig.2 fun I a ha => ?_
    have h := XNeZeroWeightTheory.addLeSuccPos hP v (Nat.not_dvd_of_pos_of_lt he (torsionPoints_2.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg hT0Impl (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change _ ≤ _
    rw [XNeZeroWeightTheory.sumIdentity_14, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
