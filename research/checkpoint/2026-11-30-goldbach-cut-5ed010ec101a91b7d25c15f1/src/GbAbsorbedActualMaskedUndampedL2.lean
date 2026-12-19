import GbAbsorbedActualMaskedDampedL2
import GbMaskedL2Undamping

namespace GoldbachAbsorbedActualMaskedUndampedL2

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion
open OAI.CompletedGauss (norm_at_least_one)
open OAI.ConcretePrimeRowBridge (outsideIdealsUpTo)
open OAI.IdealMobiusDivisorSum (primeSupport)
open OAI.ShortDraftHeckeBridge (baseChangeWeight)
open OAI.SixthPowerAverage (weightedMoebius)
open GoldbachDampedMovingL2Scale GoldbachAbsorbedActualMaskedDampedL2 GoldbachMaskedL2Undamping
open GoldbachSquarefreeTotientConvolution
open GoldbachMovingShiftedMoebius (shiftedWeight shiftedWeight_regular)
open scoped Classical BigOperators ContDiff

noncomputable section
local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" z "]" => Ideal.span ({z} : Set O)

set_option maxHeartbeats 900000 in
/-- After removing the auxiliary totient weight, the original sixth-free
column energy keeps the same detector envelope and small mask loss. The mask
may be chosen afresh for each block of sixth-free frequencies. -/
theorem actual_masked_absorbed_undamped_sixth_free_energy (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (σ ε η : ℝ) (hσ : 1 / 20 < σ) (hσ' : σ ≤ 1 / 4) (hε : 0 < ε)
    (hη : 0 < η) (hη' : η < 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : O), t ≠ 0 →
      ∀ (D : ℕ) (Y U K : ℝ), 0 < Y → b * Y ≤ D → 0 < U → 1 ≤ K →
      N[J[t]] * K * U ^ 6 ≤ Y ^ (1 + σ) → ∀ T : Finset O,
      (∀ c ∈ T, c ≠ 0 ∧ N[J[c]] ≤ K ∧
        ∀ P : Id, (UniqueFactorizationMonoid.normalizedFactors J[c]).count P < 6) →
      ∀ (M : Id), M ≠ 0 →
      (∑ c ∈ T, ‖∑ I ∈ outsideIdealsUpTo (primeSupport M ∪ reflectionExcludedPrimes q) D,
        baseChangeWeight χ I * idealRowHom (t * c) I * W (N[I] / Y)‖ ^ 2) ≤
        C * dampedSixthEnvelope σ ε K b Y U * N[M] ^ (2 * η) := by
  let p := (1 / 2 : ℝ) - 2 * η
  obtain ⟨C₀, hC₀, hApply⟩ := masked_l2_undamping p (by dsimp only [p]; linarith only [hη'])
  obtain ⟨Cd, hCd, hDamped⟩ := actual_masked_absorbed_damped_l2_decay q χ W a b ha hb hs hW σ ε η hσ hσ' hε hη
  refine ⟨C₀ * Cd, mul_pos hC₀ hCd, ?_⟩
  intro t ht D Y U K hY hD hU hK hScale T hT M hM
  let w (c : O) (I : Id) := baseChangeWeight χ I * idealRowHom (t * c) I
  let S := reflectionExcludedPrimes q
  let E := dampedSixthEnvelope σ ε K b Y U
  have hE : 0 ≤ E := dampedSixthEnvelope_nonneg _ _ _ _ _ _
    (zero_le_one.trans hK) (zero_le_one.trans hb) hY.le hU.le
  have hDamp (c : O) : dampedWeight (w c) = shiftedWeight χ (t * c) := by
    funext I
    unfold dampedWeight w shiftedWeight weightedMoebius
    ac_rfl
  have hw (c : O) : GoldbachFiniteIdealMask.IsSquarefreeWeight (w c) := by
    constructor
    · simp only [w, baseChangeWeight, UniqueFactorizationMonoid.moebius_zero, Int.cast_zero, zero_mul]
    · intro I hI
      simp only [w, OAI.ShortDraftHeckeBridge.baseChangeWeight_zero_of_not_squarefree χ I hI, zero_mul]
    · intro I J hIJ
      simp only [w, OAI.ShortDraftHeckeBridge.baseChangeWeight_mul_of_isRelPrime χ I J hIJ, map_mul]
      ring
    · intro I
      change ‖baseChangeWeight χ I * idealRowHom (t * c) I‖ ≤ 1
      rw [norm_mul]
      exact (mul_le_mul (OAI.ConcretePrimeRowBridge.baseChangeWeight_norm_le_one χ I)
        (idealRowHom_norm (t * c) I) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hone (c : O) : w c 1 = 1 := by
    simp only [w, baseChangeWeight, UniqueFactorizationMonoid.moebius_one, Int.cast_one,
      map_one, Nat.cast_one, one_mul]
  have hDecay (A : Id) (hA : A ∈ squarefreeOutside ∅ D) :
      (∑ c ∈ T, ‖GoldbachFiniteIdealMask.compactSum (dampedWeight (w c))
        (primeSupport (A * M) ∪ S) W (Y / N[A])‖ ^ 2) ≤
        (Cd * E * N[M] ^ (2 * η)) * N[A] ^ (-p) := by
    have hA0 : A ≠ 0 := (Finset.mem_filter.mp hA).2.ne_zero
    have hN := norm_at_least_one A hA0
    have hN0 := zero_lt_one.trans_le hN
    have hAM : A * M ≠ 0 := mul_ne_zero hA0 hM
    simp_rw [hDamp]
    apply (hDamped t ht D Y U K hY hD hU hK hScale T hT (A * M) hAM N[A] hN).trans_eq
    change Cd * E * N[A * M] ^ (2 * η) * N[A] ^ (-(1 / 2 : ℝ)) = _
    rw [map_mul, Nat.cast_mul, Real.mul_rpow hN0.le (Nat.cast_nonneg _)]
    have hpow : N[A] ^ (2 * η) * N[A] ^ (-(1 / 2 : ℝ)) = N[A] ^ (-p) := by
      rw [← Real.rpow_add hN0]
      congr 1
      dsimp only [p]
      ring
    rw [show Cd * E * (N[A] ^ (2 * η) * N[M] ^ (2 * η)) * N[A] ^ (-(1 / 2 : ℝ)) =
       (Cd * E * N[M] ^ (2 * η)) * (N[A] ^ (2 * η) * N[A] ^ (-(1 / 2 : ℝ))) by ring, hpow]
  have h := hApply T S (reflectionExcludedPrimes_prime q) D W b Y
    (zero_le_one.trans hb) hY (fun x hx => (hs hx).2) hD w (fun c _ => hw c) (fun c _ => hone c)
    (fun _ => M) (fun _ _ => hM) (Cd * E * N[M] ^ (2 * η)) (by positivity) hDecay
  exact h.trans_eq (by change C₀ * (Cd * E * N[M] ^ (2 * η)) = _; ring)

#print axioms actual_masked_absorbed_undamped_sixth_free_energy

end
end GoldbachAbsorbedActualMaskedUndampedL2

