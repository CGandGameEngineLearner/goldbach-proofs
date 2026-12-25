import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.MvPolynomialPrimeCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ConstantCoeffEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAtomBounds.PolynomialMvPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAtomBounds.DepWittVector

section

noncomputable section
namespace ExplicitBounds.DepZMODTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section Index
variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

private theorem unfoldExactsLe_2 {T T' : Finset ι} (h : T ⊆ T') (l : ι) : valuationLtOne_2 T l ≤ valuationLtOne_2 T' l := by
  unfold valuationLtOne_2
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
private theorem submoduleDepBound_21 {dep : ι → ℕ} {y : Pt p ι K} {ω ω' : ι → ℝ}
    (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} : submoduleDep_4 dep K y ω θ ≤ submoduleDep_4 dep K y ω' θ :=
  fun _ hQ => depIffSupport_5.2 fun a ha => (depIffSupport_5.1 hQ a ha).trans_le (supportIdentitySumLeSumLe h a)

end Index

theorem depDepIdentity_3 : PrimeDepCondition_21 := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [depIdentity_11 fun l hl => wittVectorIdentity_5 (h l ?_)]
  · exact submoduleDepBound_21 (unfoldExactsLe_2 hT)
  · by_contra h'
    exact hl (by simp [valuationLtOne_2, h'])

section Span
open WittVectorDegrees
open scoped Polynomial

private theorem lamIffSubmodule_2 (l M : ℕ) {σ α k : Type} [Field k] [Infinite k]
    {w rk : σ → ℕ} {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]} (hT : LocSubmoduleCondition_2 w rk T)
    (P : MvPolynomial σ k) (N s : ℕ) (hP : P ≠ 0) (hl : P ∈ supported k {v | rk v < l})
    (hN : PolynomialCondition w N P) (hs : 0 < s) (hM : N ≤ M * s) :
    ∃ H : MvPolynomial σ k, H ≠ 0 ∧ PolynomialCondition w (Arithmetic.ConstantTuple.arithmeticConstantTuple_4 l M) H ∧
      ∀ τ, ConstVarSaturationData rk τ → TopComapBoundConstData T τ → SupportFinsuppCondition w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M P N s with
  | zero =>
    refine ⟨1, one_ne_zero, show PolynomialCondition w 0 1 by simpa using PolynomialCondition.C (w := w) 0 (1 : k), ?_⟩
    intro τ _ _ h
    rw [show ({v | rk v < 0} : Set σ) = ∅ by simp, supported_empty, Algebra.mem_bot] at hl
    obtain ⟨c, rfl⟩ := hl
    rw [AlgHom.commutes] at h
    have hc : c ≠ 0 := by rintro rfl; simp at hP
    have := h 0 (by simp [mem_support_iff, hc])
    simp at this
    omega
  | succ l ih =>
    obtain ⟨H, U, P₁, r, hH, hAevalEqAlgebraMap_4, hPU, hSphereMembership_3, hmul⟩ := split w hP hN hs hM
    have hd : P₁ ∣ P := ⟨U, by rw [hPU, mul_comm]⟩
    have hP₁ : P₁ ≠ 0 := by rintro rfl; exact hP (by simpa using hPU)
    have hN₁ := hN.actionInProof hP hd
    have hl₁ := qMemSupported hl hP hd
    obtain ⟨Q, hPQ, polynomialCondition_12, hQl, hQ⟩ := evalEqZero_13 (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      (fun F a hF hFa => by have := hmul F a hF hFa; omega)
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) :=
      calc N ≤ M * s := hM
        _ ≤ M * (2 * (s - (s - 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    obtain ⟨R, N', s', hR, lastInProof_6, commuteInProof_56, hs'', latticeConditionM, castInProof_96⟩ :=
      elim hT.hValuePos_10 hT.iEqJ hP₁ hPQ hl₁ hQl hN₁ polynomialCondition_12 (by omega) hM'
    obtain ⟨H', hHImpl, hMulVecMulVecIdentity, hHHHs⟩ := ih _ R N' s' hR lastInProof_6 commuteInProof_56 hs'' latticeConditionM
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

end Span

private theorem gEqZero_3 (d n M p : ℕ) [Fact p.Prime] (hp : Arithmetic.ConstantTuple.arithmeticConstantTuple_2 d n M < p)
    (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : idealMvPowerSeries K fun _ : Fin d => n)
    (hθ : 0 < θ) (hN : N ≤ M * θ) (hQ : Q ∈ submoduleDep p _ K 1 N)
    (hω : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ Arithmetic.ConstantTuple.arithmeticConstantTuple_2 d n M) →
      Q ∈ submoduleDep_4 _ K (wittVector_2 p K ω) 1 θ) : Q = 0 := by
  by_contra hAevalGtElim
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have hNsImpl : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    calc N * ((p : ℝ) ^ n / p) ≤ M * (θ * ((p : ℝ) ^ n / p)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hN hq
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (Nat.cast_nonneg M)
  obtain ⟨H, hH, hAevalEqAlgebraMap_4, hPeriodicIdentity_2⟩ := lamIffSubmodule_2 (n * d) M (WittVectorDegrees.depInProof_37 (p := p) (n := d)
    (k := K)) (rename ArithmeticAllDegreesFormCondition.polynomialMvPolynomial_3 Q) _ _
    (fun h => hAevalGtElim (rename_injective ArithmeticAllDegreesFormCondition.polynomialMvPolynomial_3 ArithmeticAllDegreesFormCondition.injectiveElimInr_3 (by simpa using h)))
    (ArithmeticAllDegreesFormCondition.renameMemSupported Q) (ArithmeticAllDegreesFormCondition.renameInProof hQ) (Nat.succ_pos _) hNsImpl
  obtain ⟨H₀, rfl, hdegImpl⟩ := WittVectorDegrees.LeWeightOfNeZeroExistsRenameEqOfTheory.renameEqTotalDegree hp hAevalEqAlgebraMap_4
  refine hH ?_
  rw [ArithmeticAllDegreesFormCondition.gEqZero_3 hp hdegImpl fun ω h => ?_, map_zero]
  have h2 := hPeriodicIdentity_2 (WittVectorDegrees.trans (wittVector_2 p K ω)) (WittVectorDegrees.supportedToSubring _) (WittVectorDegrees.shiftGt_4 _) (by
    rw [ArithmeticAllDegreesFormCondition.renameIdentity_4]
    exact ArithmeticAllDegreesFormCondition.renameInProof_2 hθ (hω ω h))
  rw [WittVectorDegrees.constantCoeffIdentity_3, WittVectorDegrees.ev, aeval_rename] at h2
  simpa [Function.comp_def, wittVectorIdentity_8, aeval_eq_eval] using h2

theorem constantTuple : ArithmeticAllDegreesFormCondition := by
  intro d n M p _ hp K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn powerSeriesCoeff_13 hθ hN hQ hω z
  refine depEqZero_2.2 fun I hI => ?_
  have hdegImpl : D p K I Q ∈ submoduleDep p dep K 1 N := depIffSupport.2 fun a ha =>
    (depIffSupport.1 (depMembership I hQ) a ha).trans (sub_le_self _ (degreeNonneg (fun _ => zero_le_one) I))
  have hind (ω : Fin d → ℤ) (h : ∀ i, 0 ≤ ω i ∧ ω i ≤ Arithmetic.ConstantTuple.arithmeticConstantTuple_2 d n M) :
      D p K I Q ∈ submoduleDep_4 dep K (wittVector_2 p K fun l => eval ω (Ξ l)) 1 θ := depIffSupport_5.2 fun a ha => by
    have h1 := depIffSupport_5.1 (depMembership_14 I (hω ω h)) a ha
    have h2 : asIdealEqP p (valuationLtOne_2 T) a ≤ asIdealEqP p 1 a :=
      supportIdentitySumLeSumLe (fun l => by unfold valuationLtOne_2; split_ifs <;> simp) a
    linarith
  have h0 := gEqZero_3 d n M p hp K _ θ _ hθ hN (ArithmeticAllDegreesFormCondition.depMemMul hn powerSeriesCoeff_13 hdegImpl)
    fun ω h => ArithmeticAllDegreesFormCondition.depMembership_17 hn ω (hind ω h)
  rw [← ArithmeticAllDegreesFormCondition.evalIdentity_45 hn z, h0, map_zero]

end ExplicitBounds.DepZMODTheory
