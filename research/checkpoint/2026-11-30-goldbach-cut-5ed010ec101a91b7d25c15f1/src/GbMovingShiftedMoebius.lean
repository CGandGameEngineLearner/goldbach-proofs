import GbFiniteIdealMask
import GbMovingMaskMoebiusSaving
import GbActualShiftedSixthMoebius

namespace GoldbachMovingShiftedMoebius

open OAI OAI.SixthPowerAverage
open OAI.CanonicalRowCompletion (reflectionExcludedPrimes reflectionExcludedPrimes_prime idealRowHom idealRowHom_norm)
open OAI.ConcretePrimeRowBridge (outsideIdealsUpTo mem_outsideIdealsUpTo outsideIdealsUpTo_ne_bot)
open OAI.IdealMobiusDivisorSum (primeSupport)
open OAI.ShortDraftHeckeBridge (baseChangeWeight)
open GoldbachFiniteIdealMask (IsSquarefreeWeight compactSum compact_sum_hasSum moving_mask_uniform)
open scoped Classical BigOperators ContDiff

local notation "Eis" => OAI.ActualEisensteinCubic.O
local notation "Id" => Ideal Eis
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

noncomputable def shiftedWeight {q : ℕ} (χ : DirichletCharacter ℂ q) (c : Eis) (I : Id) : ℂ :=
  weightedMoebius χ I * idealRowHom c I

theorem shiftedWeight_regular {q : ℕ} (χ : DirichletCharacter ℂ q) (c : Eis) :
    IsSquarefreeWeight (shiftedWeight χ c) := by
  constructor
  · simp only [shiftedWeight,weightedMoebius_zero,zero_mul]
  · intro I hI
    simp only [shiftedWeight,weightedMoebius,
      OAI.ShortDraftHeckeBridge.baseChangeWeight_zero_of_not_squarefree χ I hI,zero_mul]
  · intro I J hIJ
    simp only [shiftedWeight, GoldbachMovingMaskMoebiusSaving.weighted_moebius_mul χ I J hIJ, map_mul]
    ring
  · intro I
    rw [shiftedWeight,norm_mul]
    exact (mul_le_mul (weightedMoebius_norm_le_one χ I) (idealRowHom_norm c I)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem shiftedWeight_sum {q : ℕ} (χ : DirichletCharacter ℂ q) (c : Eis)
    (S : Finset Id) (D : ℕ) (W : ℝ → ℂ) (b Y : ℝ) (hY : 0 < Y)
    (hW : ∀ x, W x ≠ 0 → x ≤ b) (hD : b*Y ≤ D) :
    compactSum (shiftedWeight χ c) S W Y =
      ∑ I ∈ outsideIdealsUpTo S D, baseChangeWeight χ I * W (N[I]/Y) * idealRowHom c I * totientDensity I := by
  unfold compactSum
  rw [(compact_sum_hasSum _ (shiftedWeight_regular χ c) S W b Y hY hW D hD).tsum_eq]
  apply Finset.sum_congr rfl
  intro I hI
  unfold shiftedWeight weightedMoebius
  ring

set_option maxHeartbeats 850000 in
/-- The shifted Poisson saving remains uniform over moving masks and rescaled columns. -/
theorem shifted_moving_mask_bound (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℝ → ℂ) (a b ε : ℝ) (ha : 0 < a) (hb : 1 ≤ b)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Eis), c ≠ 0 → ∀ (M : Id), M ≠ 0 → ∀ (Y : ℝ), 0 < Y →
      ‖compactSum (shiftedWeight χ c) (primeSupport M ∪ reflectionExcludedPrimes q) W Y‖ ≤
        C * N[Ideal.span {c}] * N[M] ^ ε * Y^(71/75+1/1000:ℝ) := by
  let S := reflectionExcludedPrimes q
  let σ : ℝ := 71/75+1/1000
  have hσ : 1/2 ≤ σ := by norm_num [σ]
  have hσ₁ : σ ≤ 1 := by norm_num [σ]
  have hσsub : 1-σ ≤ 3/50 := by norm_num [σ]
  have hbp := zero_lt_one.trans_le hb
  have hWs (x : ℝ) (hx : W x ≠ 0) : x ≤ b := (hs hx).2
  obtain ⟨A,hA⟩ := (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs).exists_bound_of_continuous hW.continuous
  have hA₀ : 0 ≤ A := (norm_nonneg (W 0)).trans (hA 0)
  obtain ⟨C,hC,hShift⟩ := GoldbachActualSixthMoebiusSaving.actual_shifted_rowHom_moebius_bound q χ W a b
    (1/1000) ha hs hW (by norm_num)
  obtain ⟨K,hK,hMask⟩ := moving_mask_uniform ε hε
  let B := C+256*b*A
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨K*B, by positivity,?_⟩
  intro c hc M hM Y hY
  let G := N[Ideal.span {c}]
  have hG : 1 ≤ G := OAI.CompletedGauss.norm_at_least_one _ (Ideal.span_singleton_eq_bot.not.mpr hc)
  have hbase (U : ℝ) (hU : 0 < U) : ‖compactSum (shiftedWeight χ c) S W U‖ ≤ (B*G)*U^σ := by
    by_cases hgood : 1 ≤ U ∧ G ≤ U^(3/50:ℝ)
    · let D := ⌈b*U⌉₊
      rw [shiftedWeight_sum χ c S D W b U hU hWs (Nat.le_ceil _)]
      have h := hShift D U hgood.1 (Nat.le_ceil _) c hc hgood.2
      apply h.trans
      have hcB : C ≤ B := le_add_of_nonneg_right (by positivity)
      exact mul_le_mul_of_nonneg_right (hcB.trans (le_mul_of_one_le_right hB.le hG)) (by positivity)
    · have hslow : U ≤ G*U^σ := by
        by_cases hU1 : 1 ≤ U
        · have hsmall : U^(3/50:ℝ) ≤ G := le_of_lt (by
            by_contra! hh
            exact hgood ⟨hU1,hh⟩)
          have hu : U^(1-σ) ≤ G := (Real.rpow_le_rpow_of_exponent_le hU1 hσsub).trans hsmall
          calc
            _ = U^(1-σ)*U^σ := by rw [← Real.rpow_add hU, sub_add_cancel, Real.rpow_one]
            _ ≤ _ := mul_le_mul_of_nonneg_right hu (by positivity)
        · have huu : U ≤ U^σ := by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hU (le_of_not_ge hU1) hσ₁
          exact huu.trans (le_mul_of_one_le_left (by positivity) hG)
      by_cases hUB : 1 ≤ b*U
      · let D := ⌈b*U⌉₊
        have hD1 : (1:ℝ) ≤ D := hUB.trans (Nat.le_ceil _)
        have hDD : (D:ℝ) ≤ 2*b*U := by
          have hh := Nat.ceil_lt_add_one (mul_nonneg hbp.le hU.le)
          change (D:ℝ) < _ at hh
          linarith only [hh,hUB]
        change ‖(∑' n, FiniteSFactor.outsideCoeff S (shiftedWeight χ c) n * W ((n:ℝ)/U))‖ ≤ _
        rw [(compact_sum_hasSum _ (shiftedWeight_regular χ c) S W b U hU hWs D (Nat.le_ceil _)).tsum_eq]
        have hcard := OAI.DescentFiberCost.finite_ideal_count_real (outsideIdealsUpTo S D) D hD1
          (outsideIdealsUpTo_ne_bot S D) (fun I hI => by exact_mod_cast (mem_outsideIdealsUpTo.mp hI).2.1)
        have hCount : ((outsideIdealsUpTo S D).card : ℝ) ≤ 256*b*U :=
          hcard.trans (by linarith only [hDD])
        have hn : (∑ I ∈ outsideIdealsUpTo S D, ‖shiftedWeight χ c I * W (N[I]/U)‖) ≤
            ((outsideIdealsUpTo S D).card : ℝ)*A := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          apply Finset.sum_le_sum
          intro I hI
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) ((shiftedWeight_regular χ c).norm_le_one I)).trans (hA _)
        calc
          _ ≤ ((outsideIdealsUpTo S D).card : ℝ)*A := (norm_sum_le _ _).trans hn
          _ ≤ 256*b*A*U := (mul_le_mul_of_nonneg_right hCount hA₀).trans_eq (by ring)
          _ ≤ (256*b*A)*(G*U^σ) := mul_le_mul_of_nonneg_left hslow (by positivity)
          _ ≤ _ := by
            have hh : 256*b*A ≤ B := le_add_of_nonneg_left hC.le
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hh (show 0 ≤ G*U^σ by positivity)
      · have he := (compact_sum_hasSum _ (shiftedWeight_regular χ c) S W b U hU hWs 1 (le_of_lt (lt_of_not_ge hUB))).tsum_eq
        change ‖(∑' n, FiniteSFactor.outsideCoeff S (shiftedWeight χ c) n * W ((n:ℝ)/U))‖ ≤ _
        rw [he]
        have hZero : (∑ I ∈ outsideIdealsUpTo S 1, shiftedWeight χ c I * W (N[I]/U)) = 0 := by
          apply Finset.sum_eq_zero
          intro I hI
          have hI1 : (1:ℝ) ≤ N[I] := by exact_mod_cast (mem_outsideIdealsUpTo.mp hI).1
          have hw : W (N[I]/U) = 0 := by
            by_contra hx
            have hv := (div_le_iff₀ hU).mp (hWs _ hx)
            linarith only [hv,hI1,lt_of_not_ge hUB]
          rw [hw,mul_zero]
        rw [hZero,norm_zero]
        positivity
  have he := hMask (shiftedWeight χ c) (shiftedWeight_regular χ c) S
    (reflectionExcludedPrimes_prime q) W b (B*G) σ (by positivity) hσ hWs hbase M hM Y hY
  exact he.trans_eq (by ring)

#print axioms shifted_moving_mask_bound

end GoldbachMovingShiftedMoebius
