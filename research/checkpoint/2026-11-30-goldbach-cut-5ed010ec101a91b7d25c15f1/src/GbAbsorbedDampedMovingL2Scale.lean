import GbDampedMovingL2Scale
import GbActualShiftAbsorbedDampedEnergy

namespace GoldbachAbsorbedDampedMovingL2Scale

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.ConcreteTraceCRT
open OAI.CanonicalQuadraticSieve (Supported)
open OAI.CompletedGauss (norm_at_least_one)
open OAI.ConcretePrimeRowBridge hiding O
open OAI.InitialMeanSquare (outsideSquarefreeIdeals outsideSquarefree_admissible)
open OAI.SixthPowerAverage (totientDensity totientDensity_norm_le_one mem_averagingRows)
open OAI.ShortDraftHeckeBridge (baseChangeWeight)
open GoldbachActualShiftAbsorbedDampedEnergy GoldbachDampedMovingL2Scale GoldbachSexticDirectDetector
open GoldbachSexticActualBootstrap (actual_uniform_transposed_endpoint)
open scoped Classical BigOperators ContDiff SchwartzMap

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" z "]" => Ideal.span ({z} : Set O)

theorem actual_rough_damped_absorbed_energy (q : ℕ) (χ : DirichletCharacter ℂ q)
    (W : ℝ → ℂ) (a b : ℝ) (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : O) (D : ℕ) (Y K : ℝ), 0 < Y → 1 ≤ K → 1 ≤ b * Y →
      ∀ T : Finset O, (∀ c ∈ T, c ≠ 0 ∧ N[J[c]] ≤ K) →
      (∑ c ∈ T, ‖∑ I ∈ outsideIdealsUpTo (reflectionExcludedPrimes q) D,
        baseChangeWeight χ I * W (N[I] / Y) * idealRowHom (t * c) I * totientDensity I‖ ^ 2) ≤
        C * directDetectorEnvelope ε K (b * Y) * (b * Y) := by
  obtain ⟨C, hC, hOp⟩ := sharpened_detector_of_uniform actual_uniform_transposed_endpoint ε hε
  let Ws : 𝓢(ℝ, ℂ) := (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs).toSchwartzMap hW
  let M := max 1 (SchwartzMap.seminorm ℝ 0 0 Ws)
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨128 * C * M ^ 2, by positivity, ?_⟩
  intro t D Y K hY hK hX T hT
  let S := reflectionExcludedPrimes q
  let F := outsideIdealsUpTo S D
  let X := b * Y
  let cols := (outsideSquarefreeIdeals S D).filter (fun I => N[I] ≤ X)
  let z (I : Id) := (baseChangeWeight χ I * W (N[I] / Y) * totientDensity I) * idealRowHom t I
  have hAdm (I : Id) (hI : I ∈ cols) := outsideSquarefree_admissible S D (reflectionExcludedPrimes_bad q) I
    (Finset.mem_filter.mp hI).1
  have hNorm (I : Id) (hI : I ∈ cols) : N[I] ≤ X := (Finset.mem_filter.mp hI).2
  have hz (I : Id) : ‖z I‖ ≤ M := by
    unfold z
    rw [norm_mul]
    calc
      _ ≤ ‖baseChangeWeight χ I * W (N[I] / Y) * totientDensity I‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (idealRowHom_norm t I)
      _ ≤ M := by
        rw [norm_mul, norm_mul]
        exact (mul_le_of_le_one_right (by positivity) (totientDensity_norm_le_one I)).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (baseChangeWeight_norm_le_one χ I)).trans
            ((Ws.norm_le_seminorm ℝ _).trans (le_max_right _ _)))
  have hCount := DescentFiberCost.finite_ideal_count_real cols X hX (fun I hI => (hAdm I hI).1) hNorm
  have hMass : (∑ I ∈ cols, ‖z I‖ ^ 2) ≤ 128 * X * M ^ 2 := by
    calc
      _ ≤ ∑ _I ∈ cols, M ^ 2 := Finset.sum_le_sum (fun I _ => pow_le_pow_left₀ (norm_nonneg _) (hz I) 2)
      _ = (cols.card : ℝ) * M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCount (sq_nonneg _)
  have hEq (c : O) : (∑ I ∈ F, baseChangeWeight χ I * W (N[I] / Y) * idealRowHom (t * c) I * totientDensity I) =
      ∑ I ∈ cols, idealRowHom c I * z I := by
    have sub : cols ⊆ F := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    calc
      _ = ∑ I ∈ cols, baseChangeWeight χ I * W (N[I] / Y) * idealRowHom (t * c) I * totientDensity I := by
        symm
        apply Finset.sum_subset sub
        intro I hIF hI
        by_cases hsI : Squarefree I
        · have hn : ¬ N[I] ≤ X := fun h => hI (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hIF, hsI⟩, h⟩)
          have hw : W (N[I] / Y) = 0 := by
            by_contra h
            exact hn ((div_le_iff₀ hY).mp (hs h).2)
          simp only [hw, mul_zero, zero_mul]
        · simp only [baseChangeWeight_zero_of_not_squarefree χ I hsI, zero_mul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro I _
        rw [idealRowHom_argument_mul]
        unfold z
        ac_rfl
  have hSub : T ⊆ rowNormDisk ⌊K⌋₊ := by
    intro c hc
    exact (mem_averagingRows (zero_le_one.trans hK)).mpr
      ⟨(hT c hc).1, by simpa only [eisEmbedding_norm_sq_eq_absNorm_span] using (hT c hc).2⟩
  have hBound := hOp K X hK hX cols (fun I hI => ⟨⟨(hAdm I hI).1, (hAdm I hI).2.2⟩, (hAdm I hI).2.1⟩) hNorm z
  have hE := directDetectorEnvelope_nonneg (ε := ε) (zero_le_one.trans hK) (zero_le_one.trans hX)
  change (∑ c ∈ T, ‖∑ I ∈ F, baseChangeWeight χ I * W (N[I] / Y) * idealRowHom (t * c) I * totientDensity I‖ ^ 2) ≤
    (128 * C * M ^ 2) * directDetectorEnvelope ε K X * X
  simp_rw [hEq]
  calc
    _ ≤ ∑ c ∈ rowNormDisk ⌊K⌋₊, ‖∑ I ∈ cols, idealRowHom c I * z I‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => sq_nonneg _)
    _ ≤ C * directDetectorEnvelope ε K X * ∑ I ∈ cols, ‖z I‖ ^ 2 := hBound
    _ ≤ C * directDetectorEnvelope ε K X * (128 * X * M ^ 2) :=
      mul_le_mul_of_nonneg_left hMass (mul_nonneg hC.le hE)
    _ = _ := by ring

/-- The energy formula also holds after rescaling below the threshold for
the averaging radius. In that case the enlarged derivative-detector term
already bounds the whole damped sum. -/
theorem actual_damped_sixth_free_absorbed_energy_all_scales (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (σ ε : ℝ) (hσ : 1 / 20 < σ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : O), t ≠ 0 →
      ∀ (D : ℕ) (Y U K : ℝ), 0 < Y → b * Y ≤ D → 0 < U → 1 ≤ K →
      N[J[t]] * K * U ^ 6 ≤ Y ^ (1 + σ) → ∀ T : Finset O,
      (∀ c ∈ T, c ≠ 0 ∧ N[J[c]] ≤ K ∧
        ∀ P : Id, (UniqueFactorizationMonoid.normalizedFactors J[c]).count P < 6) →
      (∑ c ∈ T, ‖∑ I ∈ outsideIdealsUpTo (reflectionExcludedPrimes q) D,
        baseChangeWeight χ I * W (N[I] / Y) * idealRowHom (t * c) I * totientDensity I‖ ^ 2) ≤
        C * dampedSixthEnvelope σ ε K b Y U := by
  obtain ⟨C₀, hC₀, hLarge⟩ := actual_damped_sixth_free_energy_shift_absorbed q χ W a b ha hb hs hW σ ε hσ hε
  obtain ⟨C₁, hC₁, hSmall⟩ := actual_rough_damped_absorbed_energy q χ W a b hs hW ε hε
  let C := max C₀ C₁
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro t ht D Y U K hY hD hU hK hScale T hT
  let X := b * Y
  let K' := N[J[t]] * K
  let E := dampedSixthEnvelope σ ε K b Y U
  have hK' : 1 ≤ K' := one_le_mul_of_one_le_of_one_le
    (norm_at_least_one _ (Ideal.span_singleton_eq_bot.not.mpr ht)) hK
  have hE : 0 ≤ E := dampedSixthEnvelope_nonneg _ _ _ _ _ _
    (zero_le_one.trans hK) (zero_le_one.trans hb) hY.le hU.le
  change _ ≤ C * E
  by_cases hUL : 1 ≤ U
  · have hY₁ : 1 ≤ Y := by
      by_contra hy
      have hlow : 1 ≤ N[J[t]] * K * U ^ 6 := one_le_mul_of_one_le_of_one_le hK' (one_le_pow₀ hUL)
      exact (Real.rpow_lt_one hY.le (lt_of_not_ge hy) (by positivity : 0 < 1 + σ)).not_ge
        (hlow.trans hScale)
    exact (hLarge t ht D Y U K hY₁ hD hUL hK hScale T hT).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hE)
  · by_cases hX : 1 ≤ X
    · have h := hSmall t D Y K hY hK hX T (fun c hc => ⟨(hT c hc).1, (hT c hc).2.1⟩)
      apply h.trans
      have hX' : 0 ≤ X := zero_le_one.trans hX
      have hB := directDetectorEnvelope_nonneg (ε := ε) (zero_le_one.trans hK) hX'
      have hMain : 0 ≤ Y * Y ^ (1 + σ) * Y ^ ε / U := by positivity
      have hXpow : X ≤ X ^ (1 + 2 * ε) := by
        exact (Real.rpow_one X).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
      have hU₂ : U ^ 2 ≤ 1 := by nlinarith [mul_nonneg hU.le (sub_nonneg.mpr (le_of_not_ge hUL))]
      have hRem : directDetectorEnvelope ε K X * X ≤
          (directDetectorEnvelope ε K X * X ^ (1 + 2 * ε)) / U ^ 2 := by
        exact (mul_le_mul_of_nonneg_left hXpow hB).trans
          (le_div_self (by positivity) (by positivity) hU₂)
      calc
        _ = C₁ * (directDetectorEnvelope ε K X * X) := mul_assoc ..
        _ ≤ C₁ * E := mul_le_mul_of_nonneg_left (hRem.trans (le_add_of_nonneg_left hMain)) hC₁.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hE
    · have hz (I : Id) (hI : I ∈ outsideIdealsUpTo (reflectionExcludedPrimes q) D) : W (N[I] / Y) = 0 := by
        by_contra hn
        have hI₁ : (1 : ℝ) ≤ N[I] := by exact_mod_cast (mem_outsideIdealsUpTo.mp hI).1
        exact hX (hI₁.trans ((div_le_iff₀ hY).mp (hs hn).2))
      have hZero (c : O) :
          (∑ I ∈ outsideIdealsUpTo (reflectionExcludedPrimes q) D,
            baseChangeWeight χ I * W (N[I] / Y) * idealRowHom (t * c) I * totientDensity I) = 0 := by
        apply Finset.sum_eq_zero
        intro I hI
        rw [hz I hI, mul_zero, zero_mul, zero_mul]
      simp only [hZero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero]
      exact mul_nonneg hC.le hE

#print axioms actual_rough_damped_absorbed_energy
#print axioms actual_damped_sixth_free_absorbed_energy_all_scales

/-- Uniform analytic decay of the actual damped sum on every lower column
scale Y/S, without shrinking the frequency set. -/
theorem actual_rescaled_damped_sixth_free_absorbed_energy (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (σ ε : ℝ) (hσ : 1 / 20 < σ) (hσ' : σ ≤ 1 / 4) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : O), t ≠ 0 →
      ∀ (D : ℕ) (Y U K : ℝ), 0 < Y → b * Y ≤ D → 0 < U → 1 ≤ K →
      N[J[t]] * K * U ^ 6 ≤ Y ^ (1 + σ) → ∀ T : Finset O,
      (∀ c ∈ T, c ≠ 0 ∧ N[J[c]] ≤ K ∧
        ∀ P : Id, (UniqueFactorizationMonoid.normalizedFactors J[c]).count P < 6) →
      ∀ S : ℝ, 1 ≤ S →
      (∑ c ∈ T, ‖∑ I ∈ outsideIdealsUpTo (reflectionExcludedPrimes q) D,
        baseChangeWeight χ I * W (N[I] / (Y / S)) * idealRowHom (t * c) I * totientDensity I‖ ^ 2) ≤
        C * dampedSixthEnvelope σ ε K b Y U * S ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := actual_damped_sixth_free_absorbed_energy_all_scales q χ W a b ha hb hs hW σ ε hσ hε
  refine ⟨C, hC, ?_⟩
  intro t ht D Y U K hY hD hU hK hScale T hT S hS
  let τ := (1 + σ) / 6
  let K' := N[J[t]] * K
  have hK' : 1 ≤ K' := one_le_mul_of_one_le_of_one_le
    (norm_at_least_one _ (Ideal.span_singleton_eq_bot.not.mpr ht)) hK
  have hSp := zero_lt_one.trans_le hS
  have hY' : 0 < Y / S := div_pos hY hSp
  have hU' : 0 < U / S ^ τ := div_pos hU (Real.rpow_pos_of_pos hSp _)
  have hD' : b * (Y / S) ≤ D := (mul_le_mul_of_nonneg_left (div_le_self hY.le hS) (zero_le_one.trans hb)).trans hD
  have hc : K' * (U / S ^ τ) ^ 6 ≤ (Y / S) ^ (1 + σ) := by
    rw [div_pow, ← Real.rpow_mul_natCast hSp.le, show τ * ((6 : ℕ) : ℝ) = 1 + σ by dsimp [τ]; push_cast; ring,
      ← mul_div_assoc, Real.div_rpow hY.le hSp.le]
    exact div_le_div_of_nonneg_right hScale (Real.rpow_nonneg hSp.le _)
  calc
    _ ≤ C * dampedSixthEnvelope σ ε K b (Y / S) (U / S ^ τ) :=
      h t ht D (Y / S) (U / S ^ τ) K hY' hD' hU' hK hc T hT
    _ ≤ C * (dampedSixthEnvelope σ ε K b Y U * S ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left (dampedSixthEnvelope_rescale σ ε K b Y U S hσ hσ' hε hK hb hY hU hS) hC.le
    _ = _ := by rw [mul_assoc]

#print axioms actual_rescaled_damped_sixth_free_absorbed_energy

end
end GoldbachAbsorbedDampedMovingL2Scale

