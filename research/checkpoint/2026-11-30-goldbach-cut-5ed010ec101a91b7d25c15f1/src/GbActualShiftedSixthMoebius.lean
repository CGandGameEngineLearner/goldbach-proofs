import GbActualSixthMoebiusSaving

namespace GoldbachActualSixthMoebiusSaving

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.CanonicalCoefficientClass
open OAI.CompletedGauss (completedRamifiedStep completedRamifiedStep_gt_one primeSupport)
open OAI.CubicEisenstein (fixedCuspLevelBound)
open OAI.ConcretePrimeRowBridge hiding O
open OAI.ConcreteTraceCRT
open OAI.ShortDraftHeckeBridge (baseChangeWeight)
open OAI.SixthPowerAverage
open OAI.InitialMeanSquare hiding O
open OAI.EisensteinSchwartzPoisson hiding O
open OAI.QuadraticInitialBound hiding O
open scoped Classical BigOperators SchwartzMap ContDiff

noncomputable section

local notation "Id" => Ideal O

theorem shifted_idealRowSum_average {q : ℕ} (F : Finset Id)
    (hF : ∀ I ∈ F, I ≠ ⊥)
    (hg : ∀ I ∈ F, ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I, goodLambda ∉ P)
    (χ : DirichletCharacter ℂ q) (W : ℕ → ℂ) (c : O)
    (V : 𝓢(ℝ, ℂ)) (Y : ℝ) (hY : 0 < Y) :
    let a (I : Id) := baseChangeWeight χ I * W I.absNorm * idealSexticRow F hF hg I c
    (∑' u : O, V (‖eisEmbedding u‖ ^ 2 / Y) * idealRowSum F hF hg χ W (c * u ^ 6)) =
      (Y : ℂ) * paperRadialFourier V 0 * (∑ I ∈ F, a I * totientDensity I) +
        ∑ I ∈ F, a I * maskedPrincipalRemainder (fun i : primePool F => i.val) (idealSupport F I) V Y := by
  dsimp only
  let a (I : Id) := baseChangeWeight χ I * W I.absNorm * idealSexticRow F hF hg I c
  have hs (I : Id) (u : O) : idealSexticRow F hF hg I (c * u ^ 6) =
      idealSexticRow F hF hg I c * idealSexticRow F hF hg I (u ^ 6) := by
    unfold idealSexticRow
    exact finiteSquarefreeRow_mul _ _ _ _ _
  have he (u : O) : V (‖eisEmbedding u‖ ^ 2 / Y) * idealRowSum F hF hg χ W (c * u ^ 6) =
      ∑ I ∈ F, a I * (idealSexticRow F hF hg I (u ^ 6) * V (‖eisEmbedding u‖ ^ 2 / Y)) := by
    rw [idealRowSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I _
    rw [hs]
    unfold a
    ring
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun I _ => (idealSexticRow_sixth_radial_summable F hF hg I V Y hY).mul_left _)]
  simp_rw [tsum_mul_left]
  change (∑ I ∈ F, a I * _) = (Y : ℂ) * paperRadialFourier V 0 *
    (∑ I ∈ F, a I * totientDensity I) + ∑ I ∈ F, a I * _
  calc
    _ = ∑ I ∈ F, a I * ((Y : ℂ) * paperRadialFourier V 0 * totientDensity I +
        maskedPrincipalRemainder (fun i : primePool F => i.val) (idealSupport F I) V Y) := by
      exact Finset.sum_congr rfl (fun I hI => congrArg (a I * ·) (idealSexticRow_sixth_average F hF hg hI V Y hY))
    _ = _ := by
      let K := (Y : ℂ) * paperRadialFourier V 0
      let R (I : Id) := maskedPrincipalRemainder (fun i : primePool F => i.val) (idealSupport F I) V Y
      change (∑ I ∈ F, a I * (K * totientDensity I + R I)) =
        K * (∑ I ∈ F, a I * totientDensity I) + ∑ I ∈ F, a I * R I
      have hswap : (∑ I ∈ F, a I * (K * totientDensity I)) = K * (∑ I ∈ F, a I * totientDensity I) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro I _
        exact mul_left_comm (a I) K (totientDensity I)
      simp only [mul_add, Finset.sum_add_distrib, hswap]

private theorem bounded_coeff_masked_remainder (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Finset Id) (_hF : ∀ I ∈ F, I ≠ ⊥)
      (a : Id → ℂ) (V : 𝓢(ℝ, ℂ)) (Y L G : ℝ),
      0 < Y → 1 ≤ L → 0 ≤ G → (∀ I ∈ F, ‖a I‖ ≤ G) →
      (∀ I ∈ F, a I ≠ 0 → (I.absNorm : ℝ) ≤ L) →
      ‖∑ I ∈ F, a I * maskedPrincipalRemainder (fun i : primePool F => i.val) (idealSupport F I) V Y‖ ≤
        C * G * pvControl V * L ^ (1 + ε) := by
  obtain ⟨C, hC, hDiv⟩ := SquarefreeDivisorBound.prime_support_subsets_bound ε hε
  refine ⟨128 * C, by positivity, ?_⟩
  intro F hF a V Y L G hY hL hG ha hcap
  let T := F.filter (fun I => a I ≠ 0)
  let R (I : Id) := maskedPrincipalRemainder (fun i : primePool F => i.val) (idealSupport F I) V Y
  let : ∀ i : primePool F, i.val.IsMaximal := primePool_maximal F hF
  have hFsum : (∑ I ∈ F, a I * R I) = ∑ I ∈ T, a I * R I := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro I hI hn
    rw [show a I = 0 from not_ne_iff.mp (fun h => hn (Finset.mem_filter.mpr ⟨hI, h⟩)), zero_mul]
  have hCount := DescentFiberCost.finite_ideal_count_real T L hL
    (fun I hi => hF I (Finset.mem_filter.mp hi).1)
    (fun I hi => hcap I (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
  change ‖∑ I ∈ F, a I * R I‖ ≤ _
  rw [hFsum]
  calc
    _ ≤ ∑ I ∈ T, ‖a I * R I‖ := norm_sum_le _ _
    _ ≤ ∑ _I ∈ T, G * (C * L ^ ε) * pvControl V := by
      apply Finset.sum_le_sum
      intro I hi
      obtain ⟨hI, hv⟩ := Finset.mem_filter.mp hi
      have hDiv' := (hDiv I (hF I hI)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (hcap I hI hv) hε.le) hC.le)
      have hR := maskedPrincipalRemainder_uniform (fun i : primePool F => i.val) (idealSupport F I) V Y hY
      rw [idealSupport_card F hI] at hR
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (ha I hI) (hR.trans (mul_le_mul_of_nonneg_right hDiv' (pvControl_nonneg _))) (norm_nonneg _) hG
    _ = (T.card : ℝ) * (G * (C * L ^ ε) * pvControl V) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (128 * L) * (G * (C * L ^ ε) * pvControl V) :=
      mul_le_mul_of_nonneg_right hCount (by positivity [pvControl_nonneg V])
    _ = _ := by rw [Real.rpow_add (zero_lt_one.trans_le hL), Real.rpow_one]; ring

/-- The smoothed ideal Möbius sum with the actual sextic multiplier c,
using an averaging radius exponent τ and a multiplier norm exponent s. -/
theorem actual_shifted_outside_totient_moebius_bound_of_norm_cap (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (W : ℝ → ℂ) (a b ε : ℝ) (ha : 0 < a)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W) (hε : 0 < ε)
    (s τ : ℝ) (hτ : 0 ≤ τ) (hScale : s + 6 * τ ≤ 53 / 50) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (Z : ℝ), 1 ≤ Z → b * Z ≤ D →
      ∀ c : O, c ≠ 0 → (Ideal.absNorm (Ideal.span {c}) : ℝ) ≤ Z ^ s →
        let S := reflectionExcludedPrimes q
        let F := outsideIdealsUpTo S D
        ‖∑ I ∈ F, baseChangeWeight χ I * W ((I.absNorm : ℝ) / Z) *
          idealSexticRow F (outsideIdealsUpTo_ne_bot S D) (outside_good S D (reflectionExcludedPrimes_bad q)) I c *
          totientDensity I‖ ≤ C * Z ^ ((103 / 50 - τ) / 2 + ε) := by
  let S := reflectionExcludedPrimes q
  let hbad := reflectionExcludedPrimes_bad q
  let level := fixedCuspLevelBound (reflectionConductor q)
  obtain ⟨rays, scale, hshell⟩ := exists_actual_fixedShellModels q χ
  have hTheta := hasCanonicalThetaModels_of_fixed_shell_models S (initialBase χ)
    rays scale 1 completedRamifiedStep level hshell
  obtain ⟨V, hV, hVs, hV0, hVhat⟩ := exists_averaging_test
  obtain ⟨Cm, hCm, hm⟩ := outside_mean_square_of_theta_models χ S hbad (reflectionExcludedPrimes_prime q)
    1 completedRamifiedStep level (by norm_num) completedRamifiedStep_gt_one
    (reflectionLevelBound_ge_one q (NeZero.ne q)) hTheta W a b ha hs hW (3 / 50) (2 * ε)
    (by norm_num) (by positivity)
  obtain ⟨Ce, hCe, he⟩ := bounded_coeff_masked_remainder ε hε
  let hWc : HasCompactSupport W := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  let Ws : 𝓢(ℝ, ℂ) := hWc.toSchwartzMap hW
  let G : ℝ := SchwartzMap.seminorm ℝ 0 0 Ws
  let B : ℝ := max 1 b
  let Err := Ce * G * pvControl V * B ^ (1 + ε)
  let Avg := Real.sqrt (768 * Cm)
  have hG : 0 ≤ G := apply_nonneg _ _
  have hB : 1 ≤ B := le_max_left _ _
  have hErr : 0 ≤ Err := by dsimp only [Err]; positivity [pvControl_nonneg V]
  have hAvg : 0 < Avg := Real.sqrt_pos.mpr (by positivity)
  have hhat : 0 < ‖paperRadialFourier V 0‖ := norm_pos_iff.mpr hVhat
  refine ⟨(Avg + Err) / ‖paperRadialFourier V 0‖, div_pos (by linarith) hhat, ?_⟩
  intro D Z hZ hD c hc hN
  dsimp only
  let Y := Z ^ τ
  let F := outsideIdealsUpTo S D
  let hF := outsideIdealsUpTo_ne_bot S D
  let hg := outside_good S D hbad
  let A := idealRowSum F hF hg χ (fun n => W (n / Z))
  let a₀ (I : Id) := baseChangeWeight χ I * W ((I.absNorm : ℝ) / Z) * idealSexticRow F hF hg I c
  have hZp := zero_lt_one.trans_le hZ
  have hY := Real.one_le_rpow hZ hτ
  have hYp := zero_lt_one.trans_le hY
  have hYpow : Y ^ 6 = Z ^ (6 * τ) := by
    dsimp only [Y]
    rw [← Real.rpow_mul_natCast hZp.le]
    push_cast
    rw [mul_comm]
  let T := (averagingRows Y).image (fun u => u ^ 6)
  let T' := T.image (fun u => c * u)
  have hMs : (∑ z ∈ T', ‖A z‖ ^ 2) ≤ Cm * Z * Z ^ (1 + 3 / 50 : ℝ) * Z ^ (2 * ε) := by
    apply hm D Z hZ hD T'
    · intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      have hNu : (Ideal.absNorm (Ideal.span {u}) : ℝ) ≤ Z ^ (6 * τ) := by
        simpa only [hYpow] using (averagingRows_power_norm Y hY hu).2
      calc
        _ = (Ideal.absNorm (Ideal.span {c}) : ℝ) * (Ideal.absNorm (Ideal.span {u}) : ℝ) := by
          rw [← Ideal.span_singleton_mul_span_singleton, map_mul, Nat.cast_mul]
        _ ≤ Z ^ s * Z ^ (6 * τ) := mul_le_mul hN hNu (Nat.cast_nonneg _) (by positivity)
        _ ≤ _ := by
          rw [← Real.rpow_add hZp]
          exact Real.rpow_le_rpow_of_exponent_le hZ (by linarith)
    · intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      exact mul_ne_zero hc (averagingRows_power_norm Y hY hu).1
  have hAvg2 := average_tsum_cauchy V hV hVs hV0 Y hY (fun z => A (c * z))
  have hT : (∑ z ∈ T', ‖A z‖ ^ 2) = ∑ z ∈ T, ‖A (c * z)‖ ^ 2 :=
    Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hc h)
  rw [← hT] at hAvg2
  have hpowers : 768 * Y * (Cm * Z * Z ^ (1 + 3 / 50 : ℝ) * Z ^ (2 * ε)) =
      (Avg * Z ^ ((103 / 50 + τ) / 2 + ε)) ^ 2 := by
    dsimp only [Y, Avg]
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 768 * Cm), ← Real.rpow_mul_natCast hZp.le]
    calc
      _ = (768 * Cm) * (Z ^ τ * Z ^ (1 : ℝ) * Z ^ (1 + 3 / 50 : ℝ) * Z ^ (2 * ε)) := by
        rw [Real.rpow_one]
        ring
      _ = _ := by
        rw [← Real.rpow_add hZp, ← Real.rpow_add hZp, ← Real.rpow_add hZp]
        congr 2
        push_cast
        ring
  have hAvg' : ‖∑' u : O, V (‖eisEmbedding u‖ ^ 2 / Y) * A (c * u ^ 6)‖ ≤
      Avg * Z ^ ((103 / 50 + τ) / 2 + ε) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    exact hAvg2.trans ((mul_le_mul_of_nonneg_left hMs (by positivity)).trans_eq hpowers)
  have hErr' : ‖∑ I ∈ F, a₀ I * maskedPrincipalRemainder
        (fun i : primePool F => i.val) (idealSupport F I) V Y‖ ≤ Err * Z ^ (1 + ε) := by
    have hv (I : Id) : ‖idealSexticRow F hF hg I c‖ ≤ 1 := by
      unfold idealSexticRow
      exact finiteSquarefreeRow_norm_le_one _ _ _ _
    have h := he F hF a₀ V Y (B * Z) G hYp (one_le_mul_of_one_le_of_one_le hB hZ) hG
      (fun I _ => by
        unfold a₀
        rw [norm_mul, norm_mul]
        exact ((mul_le_of_le_one_right (by positivity) (hv I)).trans
          (mul_le_of_le_one_left (norm_nonneg _) (baseChangeWeight_norm_le_one χ I))).trans
          (Ws.norm_le_seminorm ℝ _))
      (fun I _ hI => by
        have hn : W ((I.absNorm : ℝ) / Z) ≠ 0 := fun hh => hI (by simp [a₀, hh])
        exact ((div_le_iff₀ hZp).mp (hs hn).2).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 b) hZp.le))
    exact h.trans_eq (by rw [Real.mul_rpow (zero_le_one.trans hB) hZp.le]; dsimp only [Err]; ring)
  have hMain := shifted_idealRowSum_average F hF hg χ (fun n => W (n / Z)) c V Y hYp
  dsimp only at hMain
  have hSub := norm_sub_le (∑' u : O, V (‖eisEmbedding u‖ ^ 2 / Y) * A (c * u ^ 6))
    (∑ I ∈ F, a₀ I * maskedPrincipalRemainder (fun i : primePool F => i.val) (idealSupport F I) V Y)
  change _ ≤ ‖∑' u : O, V (‖eisEmbedding u‖ ^ 2 / Y) * A (c * u ^ 6)‖ + _ at hSub
  have hMain' : (∑' u : O, V (‖eisEmbedding u‖ ^ 2 / Y) * A (c * u ^ 6)) -
      (∑ I ∈ F, a₀ I * maskedPrincipalRemainder (fun i : primePool F => i.val) (idealSupport F I) V Y) =
      (Y : ℂ) * paperRadialFourier V 0 * (∑ I ∈ F, a₀ I * totientDensity I) := by
    rw [hMain, add_sub_cancel_right]
  rw [hMain', norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hYp.le] at hSub
  have hErr'' := hErr'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hZ (by linarith : 1 + ε ≤ (103 / 50 + τ) / 2 + ε)) hErr)
  apply (mul_le_mul_iff_right₀ (mul_pos hYp hhat)).mp
  exact (hSub.trans (add_le_add hAvg' hErr'')).trans_eq (by
    rw [← add_mul, show ((103 / 50 + τ) / 2 + ε : ℝ) = τ + ((103 / 50 - τ) / 2 + ε) by ring,
      Real.rpow_add hZp]
    field_simp [hhat.ne'])

theorem idealSexticRow_eq_idealRowHom_squarefree (F : Finset Id)
    (hF : ∀ I ∈ F, I ≠ ⊥)
    (hg : ∀ I ∈ F, ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I, goodLambda ∉ P)
    {I : Id} (hI : I ∈ F) (hsq : Squarefree I) (c : O) :
    idealSexticRow F hF hg I c = idealRowHom c I := by
  let : ∀ p : primePool F, p.val.IsMaximal := primePool_maximal F hF
  symm
  conv_lhs => rw [← idealSupport_product_eq F hI hsq]
  rw [map_prod]
  change (∏ p ∈ idealSupport F I, idealRowHom c p.val) =
    ∏ p ∈ idealSupport F I, CompletedGauss.actualSextic p.val (primePool_good F hg p)
      (Ideal.Quotient.mk p.val c)
  exact Finset.prod_congr rfl (fun p _ => idealRowHom_prime c p.val (primePool_good F hg p))

theorem actual_shifted_rowHom_moebius_bound_of_norm_cap (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (W : ℝ → ℂ) (a b ε : ℝ) (ha : 0 < a)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W) (hε : 0 < ε)
    (s τ : ℝ) (hτ : 0 ≤ τ) (hScale : s + 6 * τ ≤ 53 / 50) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (Z : ℝ), 1 ≤ Z → b * Z ≤ D →
      ∀ c : O, c ≠ 0 → (Ideal.absNorm (Ideal.span {c}) : ℝ) ≤ Z ^ s →
        ‖∑ I ∈ outsideIdealsUpTo (reflectionExcludedPrimes q) D, baseChangeWeight χ I *
          W ((I.absNorm : ℝ) / Z) * idealRowHom c I * totientDensity I‖ ≤
          C * Z ^ ((103 / 50 - τ) / 2 + ε) := by
  obtain ⟨C, hC, hB⟩ := actual_shifted_outside_totient_moebius_bound_of_norm_cap q χ W a b ε ha hs hW hε
    s τ hτ hScale
  refine ⟨C, hC, ?_⟩
  intro D Z hZ hD c hc hN
  have hb := hB D Z hZ hD c hc hN
  dsimp only at hb
  refine (le_of_eq (congrArg norm ?_)).trans hb
  apply Finset.sum_congr rfl
  intro I hI
  by_cases hsq : Squarefree I
  · rw [idealSexticRow_eq_idealRowHom_squarefree _ _ _ hI hsq]
  · simp only [baseChangeWeight_zero_of_not_squarefree χ I hsq, zero_mul]

theorem actual_shifted_rowHom_moebius_bound (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (W : ℝ → ℂ) (a b ε : ℝ) (ha : 0 < a)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (Z : ℝ), 1 ≤ Z → b * Z ≤ D →
      ∀ c : O, c ≠ 0 → (Ideal.absNorm (Ideal.span {c}) : ℝ) ≤ Z ^ (3 / 50 : ℝ) →
        ‖∑ I ∈ outsideIdealsUpTo (reflectionExcludedPrimes q) D, baseChangeWeight χ I *
          W ((I.absNorm : ℝ) / Z) * idealRowHom c I * totientDensity I‖ ≤
          C * Z ^ ((71 : ℝ) / 75 + ε) := by
  have h := actual_shifted_rowHom_moebius_bound_of_norm_cap q χ W a b ε ha hs hW hε
    (3 / 50) (1 / 6) (by norm_num) (by norm_num)
  simpa only [show ((103 / 50 - 1 / 6) / 2 : ℝ) = 71 / 75 by norm_num] using h

#print axioms actual_shifted_outside_totient_moebius_bound_of_norm_cap
#print axioms idealSexticRow_eq_idealRowHom_squarefree
#print axioms actual_shifted_rowHom_moebius_bound_of_norm_cap
#print axioms actual_shifted_rowHom_moebius_bound

end
end GoldbachActualSixthMoebiusSaving
