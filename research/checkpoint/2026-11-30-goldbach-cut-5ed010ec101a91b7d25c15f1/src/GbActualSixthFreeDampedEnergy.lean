import GbSixthFreeFrequencyFibres
import SexticDirectDetectorActual

namespace GoldbachActualSixthFreeDampedEnergy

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
open OAI.CanonicalQuadraticSieve (fixedBadPrimes Supported)
open GoldbachActualSixthMoebiusSaving GoldbachSixthFreeFrequencyFibres
open GoldbachSexticDirectDetector
open GoldbachSexticActualBootstrap (actual_uniform_transposed_endpoint)
open scoped Classical BigOperators SchwartzMap ContDiff

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" z "]" => Ideal.span ({z} : Set O)

private theorem actual_shifted_remainder_lattice_energy (q : ℕ) (χ : DirichletCharacter ℂ q)
    (W : ℝ → ℂ) (a b : ℝ) (hb : 1 ≤ b)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (ε : ℝ) (hε : 0 < ε) (V : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (Y U K : ℝ), 1 ≤ Y → 0 < U → 1 ≤ K →
      ∀ T : Finset O, (∀ c ∈ T, c ≠ 0 ∧ N[J[c]] ≤ K) →
      let F := outsideIdealsUpTo (reflectionExcludedPrimes q) D
      (∑ c ∈ T, ‖∑ I ∈ F, baseChangeWeight χ I * W (N[I] / Y) * idealRowHom c I *
        maskedPrincipalRemainder (fun i : primePool F => i.val) (idealSupport F I) V U‖ ^ 2) ≤
        C * directDetectorEnvelope ε K (b * Y) * (b * Y) ^ (1 + 2 * ε) := by
  obtain ⟨Cv, hCv, hOp⟩ := sharpened_detector_of_uniform actual_uniform_transposed_endpoint ε hε
  obtain ⟨Cd, hCd, hDiv⟩ := SquarefreeDivisorBound.prime_support_subsets_bound ε hε
  let Ws : 𝓢(ℝ, ℂ) := (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs).toSchwartzMap hW
  let M := SchwartzMap.seminorm ℝ 0 0 Ws
  let Q := max 1 (M * Cd * pvControl V)
  have hM : 0 ≤ M := apply_nonneg _ _
  have hQ : 0 < Q := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨128 * Cv * Q ^ 2, by positivity, ?_⟩
  intro D Y U K hY hU hK T hT
  dsimp only
  let S := reflectionExcludedPrimes q
  let F := outsideIdealsUpTo S D
  let X : ℝ := b * Y
  let cols := (outsideSquarefreeIdeals S D).filter (fun I => N[I] ≤ X)
  let R (I : Id) := maskedPrincipalRemainder (fun i : primePool F => i.val) (idealSupport F I) V U
  let z (I : Id) := baseChangeWeight χ I * W (N[I] / Y) * R I
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le hb hY
  let : ∀ i : primePool F, i.val.IsMaximal := primePool_maximal F (outsideIdealsUpTo_ne_bot S D)
  have hAdm (I : Id) (hI : I ∈ cols) := outsideSquarefree_admissible S D (reflectionExcludedPrimes_bad q) I
    (Finset.mem_filter.mp hI).1
  have hNorm (I : Id) (hI : I ∈ cols) : N[I] ≤ X := (Finset.mem_filter.mp hI).2
  have hz (I : Id) (hI : I ∈ cols) : ‖z I‖ ≤ Q * X ^ ε := by
    have hIF : I ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1
    have hD := (hDiv I (hAdm I hI).1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (hNorm I hI) hε.le) hCd.le)
    have hR := maskedPrincipalRemainder_uniform (fun i : primePool F => i.val) (idealSupport F I) V U hU
    rw [idealSupport_card F hIF] at hR
    have hRw : ‖R I‖ ≤ Cd * X ^ ε * pvControl V := hR.trans
      (mul_le_mul_of_nonneg_right hD (pvControl_nonneg V))
    unfold z
    rw [norm_mul, norm_mul]
    calc
      _ ≤ M * (Cd * X ^ ε * pvControl V) := mul_le_mul
        ((mul_le_of_le_one_left (norm_nonneg _) (baseChangeWeight_norm_le_one χ I)).trans (Ws.norm_le_seminorm ℝ _))
        hRw (norm_nonneg _) hM
      _ = (M * Cd * pvControl V) * X ^ ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hCount := DescentFiberCost.finite_ideal_count_real cols X hX (fun I hI => (hAdm I hI).1) hNorm
  have hMass : (∑ I ∈ cols, ‖z I‖ ^ 2) ≤ 128 * Q ^ 2 * X ^ (1 + 2 * ε) := by
    calc
      _ ≤ ∑ _I ∈ cols, (Q * X ^ ε) ^ 2 := Finset.sum_le_sum
        (fun I hI => pow_le_pow_left₀ (norm_nonneg _) (hz I hI) 2)
      _ = (cols.card : ℝ) * (Q * X ^ ε) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (128 * X) * (Q * X ^ ε) ^ 2 := mul_le_mul_of_nonneg_right hCount (sq_nonneg _)
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast (zero_le_one.trans hX),
          Real.rpow_add (zero_lt_one.trans_le hX), Real.rpow_one]
        push_cast
        rw [mul_comm ε 2]
        ring
  have hEq (c : O) : (∑ I ∈ F, baseChangeWeight χ I * W (N[I] / Y) * idealRowHom c I * R I) =
      ∑ I ∈ cols, idealRowHom c I * z I := by
    have sub : cols ⊆ F := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    calc
      _ = ∑ I ∈ cols, baseChangeWeight χ I * W (N[I] / Y) * idealRowHom c I * R I := by
        symm
        apply Finset.sum_subset sub
        intro I hIF hI
        by_cases hsI : Squarefree I
        · have hn : ¬ N[I] ≤ X := fun h => hI (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hIF, hsI⟩, h⟩)
          have hw : W (N[I] / Y) = 0 := by
            by_contra h
            exact hn ((div_le_iff₀ (zero_lt_one.trans_le hY)).mp (hs h).2)
          simp only [hw, mul_zero, zero_mul]
        · simp only [baseChangeWeight_zero_of_not_squarefree χ I hsI, zero_mul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro I _
        unfold z
        ac_rfl
  have hSub : T ⊆ rowNormDisk ⌊K⌋₊ := by
    intro c hc
    exact (mem_averagingRows (zero_le_one.trans hK)).mpr
      ⟨(hT c hc).1, by simpa only [eisEmbedding_norm_sq_eq_absNorm_span] using (hT c hc).2⟩
  have hBound := hOp K X hK hX cols (fun I hI => ⟨⟨(hAdm I hI).1, (hAdm I hI).2.2⟩, (hAdm I hI).2.1⟩) hNorm z
  have hE := directDetectorEnvelope_nonneg (ε := ε) (zero_le_one.trans hK) (zero_le_one.trans hX)
  change (∑ c ∈ T, ‖∑ I ∈ F, baseChangeWeight χ I * W (N[I] / Y) * idealRowHom c I * R I‖ ^ 2) ≤
    _ * directDetectorEnvelope ε K X * X ^ (1 + 2 * ε)
  simp_rw [hEq]
  calc
    _ ≤ ∑ c ∈ rowNormDisk ⌊K⌋₊, ‖∑ I ∈ cols, idealRowHom c I * z I‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => sq_nonneg _)
    _ ≤ Cv * directDetectorEnvelope ε K X * ∑ I ∈ cols, ‖z I‖ ^ 2 := hBound
    _ ≤ Cv * directDetectorEnvelope ε K X * (128 * Q ^ 2 * X ^ (1 + 2 * ε)) :=
      mul_le_mul_of_nonneg_left hMass (mul_nonneg hCv.le hE)
    _ = _ := by ring

private theorem actual_shifted_theta_average_energy (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (σ ε : ℝ) (hσ : 1 / 20 < σ) (hε : 0 < ε)
    (V : 𝓢(ℝ, ℂ)) (hV : ∀ x, ‖V x‖ ≤ 1)
    (hVs : Function.support (V : ℝ → ℂ) ⊆ Set.Icc (1 / 2) 1) (hV0 : V 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : O), t ≠ 0 → ∀ (D : ℕ) (Y U K : ℝ), 1 ≤ Y → b * Y ≤ D → 1 ≤ U →
      N[J[t]] * K * U ^ 6 ≤ Y ^ (1 + σ) → ∀ T : Finset O,
      (∀ c ∈ T, c ≠ 0 ∧ N[J[c]] ≤ K ∧
        ∀ P : Id, (UniqueFactorizationMonoid.normalizedFactors J[c]).count P < 6) →
      let S := reflectionExcludedPrimes q
      let F := outsideIdealsUpTo S D
      let A := idealRowSum F (outsideIdealsUpTo_ne_bot S D) (outside_good S D (reflectionExcludedPrimes_bad q))
        χ (fun n => W (n / Y))
      (∑ c ∈ T, ‖∑' u : O, V (‖eisEmbedding u‖ ^ 2 / U) * A ((t * c) * u ^ 6)‖ ^ 2) ≤
        C * U * (Y * Y ^ (1 + σ) * Y ^ ε) := by
  let S := reflectionExcludedPrimes q
  let hbad := reflectionExcludedPrimes_bad q
  let level := fixedCuspLevelBound (reflectionConductor q)
  obtain ⟨rays, scale, hshell⟩ := exists_actual_fixedShellModels q χ
  have hTheta := hasCanonicalThetaModels_of_fixed_shell_models S (initialBase χ)
    rays scale 1 completedRamifiedStep level hshell
  obtain ⟨C, hC, hm⟩ := outside_mean_square_of_theta_models χ S hbad (reflectionExcludedPrimes_prime q)
    1 completedRamifiedStep level (by norm_num) completedRamifiedStep_gt_one
    (reflectionLevelBound_ge_one q (NeZero.ne q)) hTheta W a b ha hs hW σ ε hσ hε
  refine ⟨4608 * C, by positivity, ?_⟩
  intro t ht D Y U K hY hD hU hScale T hT
  dsimp only
  let F := outsideIdealsUpTo S D
  let A := idealRowSum F (outsideIdealsUpTo_ne_bot S D) (outside_good S D hbad) χ (fun n => W (n / Y))
  let R := (T ×ˢ (averagingRows U).image (fun u => u ^ 6)).image (fun p => p.1 * p.2)
  let R' := R.image (fun z => t * z)
  have hMain := shifted_sixth_free_average_energy T U hU (fun c hc => ⟨(hT c hc).1, (hT c hc).2.2⟩)
    V hV hVs hV0 (fun z => A (t * z))
  dsimp only at hMain
  simp_rw [← mul_assoc t] at hMain
  change _ ≤ 4608 * U * ∑ z ∈ R, ‖A (t * z)‖ ^ 2 at hMain
  have hPush : (∑ z ∈ R', ‖A z‖ ^ 2) = ∑ z ∈ R, ‖A (t * z)‖ ^ 2 :=
    Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ ht h)
  rw [← hPush] at hMain
  apply hMain.trans
  have hR (z : O) (hz : z ∈ R') : z ≠ 0 ∧ N[J[z]] ≤ Y ^ (1 + σ) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨⟨c, u⟩, hp, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hc, hu⟩ := Finset.mem_product.mp hp
    have hu' := averagingRows_power_norm U hU hu
    refine ⟨mul_ne_zero ht (mul_ne_zero (hT c hc).1 hu'.1), ?_⟩
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      map_mul, map_mul, Nat.cast_mul, Nat.cast_mul]
    calc
      _ ≤ N[J[t]] * (K * U ^ 6) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hT c hc).2.1 hu'.2 (Nat.cast_nonneg _)
          ((Nat.cast_nonneg (Ideal.absNorm J[c])).trans (hT c hc).2.1)) (Nat.cast_nonneg _)
      _ ≤ _ := by rw [← mul_assoc]; exact hScale
  have hMS := hm D Y hY hD R' (fun z hz => (hR z hz).2) (fun z hz => (hR z hz).1)
  exact (mul_le_mul_of_nonneg_left hMS (by positivity [show 0 ≤ U from zero_le_one.trans hU])).trans_eq (by ring)

/-- For genuine sixth-free frequency representatives, the norm-twisted
Möbius sum with the Poisson density factor has a two-term energy bound.
The main term comes from the actual reflected mean square, and the error
retains its actual masked principal Poisson coefficient. -/
theorem actual_damped_sixth_free_energy_shift_mul (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (σ ε : ℝ) (hσ : 1 / 20 < σ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : O), t ≠ 0 →
      ∀ (D : ℕ) (Y U K : ℝ), 1 ≤ Y → b * Y ≤ D → 1 ≤ U → 1 ≤ K →
      N[J[t]] * K * U ^ 6 ≤ Y ^ (1 + σ) → ∀ T : Finset O,
      (∀ c ∈ T, c ≠ 0 ∧ N[J[c]] ≤ K ∧
        ∀ P : Id, (UniqueFactorizationMonoid.normalizedFactors J[c]).count P < 6) →
      (∑ c ∈ T, ‖∑ I ∈ outsideIdealsUpTo (reflectionExcludedPrimes q) D,
        baseChangeWeight χ I * W (N[I] / Y) * idealRowHom (t * c) I * totientDensity I‖ ^ 2) ≤
        C * ((Y * Y ^ (1 + σ) * Y ^ ε) / U +
          (directDetectorEnvelope ε (N[J[t]] * K) (b * Y) * (b * Y) ^ (1 + 2 * ε)) / U ^ 2) := by
  obtain ⟨V, hV, hVs, hV0, hVhat⟩ := exists_averaging_test
  obtain ⟨Cm, hCm, hm⟩ := actual_shifted_theta_average_energy q χ W a b ha hs hW σ ε hσ hε V hV hVs hV0
  obtain ⟨Cr, hCr, hr⟩ := actual_shifted_remainder_lattice_energy q χ W a b hb hs hW ε hε V
  let P := ‖paperRadialFourier V 0‖
  have hP : 0 < P := norm_pos_iff.mpr hVhat
  refine ⟨2 * (Cm + Cr) / P ^ 2, by positivity, ?_⟩
  intro t ht D Y U K hY hD hU hK hScale T hT
  let S := reflectionExcludedPrimes q
  let F := outsideIdealsUpTo S D
  let hF := outsideIdealsUpTo_ne_bot S D
  let hg := outside_good S D (reflectionExcludedPrimes_bad q)
  let B (c : O) (I : Id) := baseChangeWeight χ I * W (N[I] / Y) * idealRowHom (t * c) I
  let M (c : O) := ∑ I ∈ F, B c I * totientDensity I
  let R (c : O) := ∑ I ∈ F, B c I * maskedPrincipalRemainder (fun i : primePool F => i.val) (idealSupport F I) V U
  let A (c : O) := ∑' u : O, V (‖eisEmbedding u‖ ^ 2 / U) * idealRowSum F hF hg χ (fun n => W (n / Y)) ((t * c) * u ^ 6)
  let Hy := Y * Y ^ (1 + σ) * Y ^ ε
  let K' := N[J[t]] * K
  let Hr := directDetectorEnvelope ε K' (b * Y) * (b * Y) ^ (1 + 2 * ε)
  have hYp := zero_lt_one.trans_le hY
  have hUp := zero_lt_one.trans_le hU
  have hK' : 1 ≤ K' := one_le_mul_of_one_le_of_one_le
    (OAI.CompletedGauss.norm_at_least_one _ (Ideal.span_singleton_eq_bot.not.mpr ht)) hK
  have hHy : 0 ≤ Hy := by unfold Hy; positivity
  have hHr : 0 ≤ Hr := mul_nonneg
    (directDetectorEnvelope_nonneg (zero_le_one.trans hK') (by positivity)) (by positivity)
  have hMain : (∑ c ∈ T, ‖A c‖ ^ 2) ≤ Cm * U * Hy := hm t ht D Y U K hY hD hU hScale T hT
  have hRem : (∑ c ∈ T, ‖R c‖ ^ 2) ≤ Cr * Hr := by
    let T' := T.image (fun c => t * c)
    let R' (c : O) := ∑ I ∈ F, baseChangeWeight χ I * W (N[I] / Y) * idealRowHom c I *
      maskedPrincipalRemainder (fun i : primePool F => i.val) (idealSupport F I) V U
    have hTP (c : O) (hc : c ∈ T') : c ≠ 0 ∧ N[J[c]] ≤ K' := by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
      refine ⟨mul_ne_zero ht (hT d hd).1, ?_⟩
      rw [← Ideal.span_singleton_mul_span_singleton, map_mul, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (hT d hd).2.1 (Nat.cast_nonneg _)
    have h := hr D Y U K' hY hUp hK' T' hTP
    change (∑ c ∈ T', ‖R' c‖ ^ 2) ≤ Cr * directDetectorEnvelope ε K' (b * Y) * (b * Y) ^ (1 + 2 * ε) at h
    rw [Finset.sum_image (fun _ _ _ _ e => mul_left_cancel₀ ht e)] at h
    simpa only [R, B, R', Hr, mul_assoc] using h
  have hSwap (c : O) (L : Id → ℂ) :
      (∑ I ∈ F, baseChangeWeight χ I * W (N[I] / Y) * idealSexticRow F hF hg I (t * c) * L I) =
      ∑ I ∈ F, B c I * L I := by
    apply Finset.sum_congr rfl
    intro I hI
    by_cases hsq : Squarefree I
    · rw [idealSexticRow_eq_idealRowHom_squarefree F hF hg hI hsq]
    · simp only [B, baseChangeWeight_zero_of_not_squarefree χ I hsq, zero_mul]
  have hId (c : O) : A c = (U : ℂ) * paperRadialFourier V 0 * M c + R c := by
    have he := shifted_idealRowSum_average F hF hg χ (fun n => W (n / Y)) (t * c) V U hUp
    dsimp only at he
    rw [hSwap c totientDensity] at he
    rw [hSwap c (fun I => maskedPrincipalRemainder (fun i : primePool F => i.val) (idealSupport F I) V U)] at he
    exact he
  have hPoint (c : O) : (U * P) ^ 2 * ‖M c‖ ^ 2 ≤ 2 * (‖A c‖ ^ 2 + ‖R c‖ ^ 2) := by
    have h := norm_sub_le (A c) (R c)
    have he : A c - R c = (U : ℂ) * paperRadialFourier V 0 * M c := by rw [hId c, add_sub_cancel_right]
    rw [he, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hUp.le] at h
    change U * P * ‖M c‖ ≤ ‖A c‖ + ‖R c‖ at h
    calc
      _ = (U * P * ‖M c‖) ^ 2 := by ring
      _ ≤ (‖A c‖ + ‖R c‖) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
      _ ≤ _ := by nlinarith only [sq_nonneg (‖A c‖ - ‖R c‖)]
  change (∑ c ∈ T, ‖M c‖ ^ 2) ≤ _ * (Hy / U + Hr / U ^ 2)
  apply (mul_le_mul_iff_right₀ (pow_pos (mul_pos hUp hP) 2)).mp
  calc
    _ = ∑ c ∈ T, (U * P) ^ 2 * ‖M c‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ∑ c ∈ T, 2 * (‖A c‖ ^ 2 + ‖R c‖ ^ 2) := Finset.sum_le_sum (fun c _ => hPoint c)
    _ = 2 * ((∑ c ∈ T, ‖A c‖ ^ 2) + ∑ c ∈ T, ‖R c‖ ^ 2) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * (Cm * U * Hy + Cr * Hr) := mul_le_mul_of_nonneg_left (add_le_add hMain hRem) (by norm_num)
    _ ≤ 2 * ((Cm + Cr) * (U * Hy + Hr)) := by
      nlinarith only [mul_nonneg (mul_nonneg hCr.le hUp.le) hHy, mul_nonneg hCm.le hHr]
    _ = _ := by field_simp [hUp.ne', hP.ne']

#print axioms actual_shifted_remainder_lattice_energy
#print axioms actual_shifted_theta_average_energy
#print axioms actual_damped_sixth_free_energy_shift_mul

theorem actual_damped_sixth_free_energy (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (σ ε : ℝ) (hσ : 1 / 20 < σ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (Y U K : ℝ), 1 ≤ Y → b * Y ≤ D → 1 ≤ U → 1 ≤ K →
      K * U ^ 6 ≤ Y ^ (1 + σ) → ∀ T : Finset O,
      (∀ c ∈ T, c ≠ 0 ∧ N[J[c]] ≤ K ∧
        ∀ P : Id, (UniqueFactorizationMonoid.normalizedFactors J[c]).count P < 6) →
      (∑ c ∈ T, ‖∑ I ∈ outsideIdealsUpTo (reflectionExcludedPrimes q) D,
        baseChangeWeight χ I * W (N[I] / Y) * idealRowHom c I * totientDensity I‖ ^ 2) ≤
        C * ((Y * Y ^ (1 + σ) * Y ^ ε) / U +
          (directDetectorEnvelope ε K (b * Y) * (b * Y) ^ (1 + 2 * ε)) / U ^ 2) := by
  obtain ⟨C, hC, hB⟩ := actual_damped_sixth_free_energy_shift_mul q χ W a b ha hb hs hW σ ε hσ hε
  refine ⟨C, hC, ?_⟩
  simpa only [Ideal.span_singleton_one, Ideal.absNorm_top, Nat.cast_one, one_mul] using hB 1 one_ne_zero

#print axioms actual_damped_sixth_free_energy

end
end GoldbachActualSixthFreeDampedEnergy
