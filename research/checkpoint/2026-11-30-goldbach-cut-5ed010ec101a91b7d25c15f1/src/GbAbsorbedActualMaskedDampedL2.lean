import GbAbsorbedDampedMovingL2Scale
import GbCompactL2MovingMask
import GbMovingShiftedMoebius

namespace GoldbachAbsorbedActualMaskedDampedL2

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion
open OAI.CompletedGauss (norm_at_least_one)
open OAI.ConcretePrimeRowBridge (outsideIdealsUpTo)
open OAI.IdealMobiusDivisorSum (primeSupport)
open OAI.SixthPowerAverage (weightedMoebius totientDensity)
open GoldbachDampedMovingL2Scale GoldbachAbsorbedDampedMovingL2Scale GoldbachCompactL2MovingMask GoldbachFiniteIdealMask
open GoldbachMovingShiftedMoebius (shiftedWeight shiftedWeight_regular)
open scoped Classical BigOperators ContDiff

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" z "]" => Ideal.span ({z} : Set O)

private theorem quarter_scale_factor_sq (E Y y : ℝ) (hE : 0 ≤ E) (hY : 0 < Y) (hy : 0 < y) :
    (Real.sqrt E / Y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ)) ^ 2 = E * (Y / y) ^ (-(1 / 2 : ℝ)) := by
  rw [mul_pow, div_pow, Real.sq_sqrt hE, ← Real.rpow_mul_natCast hY.le, ← Real.rpow_mul_natCast hy.le,
    show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num,
    Real.rpow_neg (div_nonneg hY.le hy.le), Real.div_rpow hY.le hy.le, inv_div]
  ring

/-- A mask common to the c-block may vary across the outer sixth root u.
The damped c-energy retains decay on every reduced column scale Y/L. -/
theorem actual_masked_absorbed_damped_l2_decay (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (σ ε η : ℝ) (hσ : 1 / 20 < σ) (hσ' : σ ≤ 1 / 4) (hε : 0 < ε) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : O), t ≠ 0 →
      ∀ (D : ℕ) (Y U K : ℝ), 0 < Y → b * Y ≤ D → 0 < U → 1 ≤ K →
      N[J[t]] * K * U ^ 6 ≤ Y ^ (1 + σ) → ∀ T : Finset O,
      (∀ c ∈ T, c ≠ 0 ∧ N[J[c]] ≤ K ∧
        ∀ P : Id, (UniqueFactorizationMonoid.normalizedFactors J[c]).count P < 6) →
      ∀ (M : Id), M ≠ 0 → ∀ L : ℝ, 1 ≤ L →
      (∑ c ∈ T, ‖compactSum (shiftedWeight χ (t * c)) (primeSupport M ∪ reflectionExcludedPrimes q) W (Y / L)‖ ^ 2) ≤
        C * dampedSixthEnvelope σ ε K b Y U * N[M] ^ (2 * η) * L ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨Cd, hCd, hd⟩ := actual_rescaled_damped_sixth_free_absorbed_energy q χ W a b ha hb hs hW σ ε hσ hσ' hε
  obtain ⟨Cm, hCm, hm⟩ := compactL2_moving_mask η hη
  refine ⟨Cm ^ 2 * Cd, by positivity, ?_⟩
  intro t ht D Y U K hY hD hU hK hScale T hT M hM L hL
  let S := reflectionExcludedPrimes q
  let w (c : O) := shiftedWeight χ (t * c)
  let E := dampedSixthEnvelope σ ε K b Y U
  let C₀ := Real.sqrt (Cd * E) / Y ^ (1 / 4 : ℝ)
  have hE : 0 ≤ E := dampedSixthEnvelope_nonneg _ _ _ _ _ _
    (zero_le_one.trans hK) (zero_le_one.trans hb) hY.le hU.le
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  have hShift (y : ℝ) (hy : 0 < y) (hyY : y ≤ Y) : compactL2 T w S W y ≤ C₀ * y ^ (1 / 4 : ℝ) := by
    have hL' : 1 ≤ Y / y := (one_le_div hy).mpr hyY
    have hEq : Y / (Y / y) = y := by field_simp [hY.ne', hy.ne']
    have h := hd t ht D Y U K hY hD hU hK hScale T hT (Y / y) hL'
    rw [hEq] at h
    have hDy : b * y ≤ D := (mul_le_mul_of_nonneg_left hyY (zero_le_one.trans hb)).trans hD
    have hCompact (c : O) : compactSum (w c) S W y =
        ∑ I ∈ outsideIdealsUpTo S D, OAI.ShortDraftHeckeBridge.baseChangeWeight χ I * W (N[I] / y) *
          idealRowHom (t * c) I * totientDensity I := by
      unfold compactSum
      rw [(compact_sum_hasSum (w c) (shiftedWeight_regular χ (t * c)) S W b y hy (fun z hz => (hs hz).2) D hDy).tsum_eq]
      apply Finset.sum_congr rfl
      intro I _
      unfold w shiftedWeight weightedMoebius
      ac_rfl
    apply (sq_le_sq₀ (finiteL2_nonneg _ _) (by positivity)).mp
    change finiteL2 T (fun c => compactSum (w c) S W y) ^ 2 ≤ _
    rw [finiteL2_sq, quarter_scale_factor_sq (Cd * E) Y y (mul_nonneg hCd.le hE) hY hy]
    simp_rw [hCompact]
    exact h
  have hLp := zero_lt_one.trans_le hL
  have hy := div_pos hY hLp
  have hyY := div_le_self hY.le hL
  have h := hm T w (fun c _ => shiftedWeight_regular χ (t * c)) S (reflectionExcludedPrimes_prime q)
    W b Y C₀ hC₀ (fun z hz => (hs hz).2) hShift M hM (Y / L) hy hyY
  have hSq := pow_le_pow_left₀ (finiteL2_nonneg _ _) h 2
  change finiteL2 T (fun c => compactSum (w c) (primeSupport M ∪ S) W (Y / L)) ^ 2 ≤ _ at hSq
  rw [finiteL2_sq] at hSq
  apply hSq.trans_eq
  have hL' : Y / (Y / L) = L := by field_simp [hY.ne', hLp.ne']
  rw [show Cm * C₀ * N[M] ^ η * (Y / L) ^ (1 / 4 : ℝ) =
      Cm * N[M] ^ η * (C₀ * (Y / L) ^ (1 / 4 : ℝ)) by ring,
    mul_pow, mul_pow, quarter_scale_factor_sq (Cd * E) Y (Y / L) (mul_nonneg hCd.le hE) hY hy,
    hL', ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    show η * ((2 : ℕ) : ℝ) = 2 * η by push_cast; ring]
  ring

#print axioms actual_masked_absorbed_damped_l2_decay

end
end GoldbachAbsorbedActualMaskedDampedL2

