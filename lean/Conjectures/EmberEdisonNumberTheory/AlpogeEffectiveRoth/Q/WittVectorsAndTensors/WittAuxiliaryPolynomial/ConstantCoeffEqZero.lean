module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.Split
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.MvPolynomial
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.SupportedResultant

@[expose] public section

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

theorem constantCoeffEqZero_3 (l M : ℕ) : ∃ D : ℕ, ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, LocSubmoduleCondition_2 w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → PolynomialCondition w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ PolynomialCondition w D H ∧
        ∀ τ, ConstVarSaturationData rk τ → TopComapBoundConstData T τ → SupportFinsuppCondition w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    refine ⟨0, fun {σ α k} _ _ {w rk T} hT P N s hP hl hN hs hM => ⟨1, one_ne_zero, ?_, ?_⟩⟩
    · simpa using PolynomialCondition.C (w := w) 0 (1 : k)
    · intro τ _ _ h
      exfalso
      have h0 : ({v | rk v < 0} : Set σ) = ∅ := by simp
      rw [h0, supported_empty, Algebra.mem_bot] at hl
      obtain ⟨c, rfl⟩ := hl
      rw [AlgHom.commutes] at h
      have hc : c ≠ 0 := by rintro rfl; simp at hP
      have := h 0 (by simp [mem_support_iff, hc])
      simp at this
      omega
  | succ l ih =>
    obtain ⟨D, hD⟩ := ih (8 * (2 * M + 1) ^ 2)
    refine ⟨2 * M + D, fun {σ α k} _ _ {w rk T} hT P N s hP hl hN hs hM => ?_⟩
    obtain ⟨H, U, P₁, r, hH, hAevalEqAlgebraMap_4, hPU, hSphereMembership_3, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [hPU, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; simp at hPU; exact hP hPU
    have hN₁ := hN.actionInProof hP hd
    have hl₁ := qMemSupported hl hP hd
    obtain ⟨Q, hPQ, polynomialCondition_12, hQl, hQ⟩ := evalEqZero_13 (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hs' : 0 < s - (s - 1) / 2 := by omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) := by
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, lastInProof_6, commuteInProof_56, hs'', latticeConditionM, castInProof_96⟩ :=
      elim hT.hValuePos_10 hT.iEqJ hP₁ hPQ hl₁ hQl hN₁ polynomialCondition_12 hs' hM'
    obtain ⟨H', hHImpl, hMulVecMulVecIdentity, hHHHs⟩ := hD hT R N' s' hR lastInProof_6 commuteInProof_56 hs'' latticeConditionM
    refine ⟨H * H', mul_ne_zero hH hHImpl, hAevalEqAlgebraMap_4.mul hMulVecMulVecIdentity, fun τ ht hc h => ?_⟩
    rw [map_mul, map_mul]
    by_cases hU : constantCoeff (τ U) = 0
    · obtain ⟨G, hG⟩ := hSphereMembership_3
      have : constantCoeff (τ H) ^ r = 0 := by
        rw [← map_pow, ← map_pow, hG, map_mul, map_mul, hU, zero_mul]
      rw [eq_zero_of_pow_eq_zero this, zero_mul]
    · rw [hPU, map_mul] at h
      have h₁ := h.aInProof hU
      rw [hHHHs τ ht hc (castInProof_96 τ ht (h₁.mono (by omega)) (hQ τ hc s h₁)), mul_zero]

end WittVectorDegrees
