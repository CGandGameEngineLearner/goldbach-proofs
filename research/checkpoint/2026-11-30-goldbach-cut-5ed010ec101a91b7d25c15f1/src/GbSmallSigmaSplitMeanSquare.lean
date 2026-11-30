import GbFrozenActualOaiMomentEndpoint

namespace GoldbachSmallSigmaSplitSample

open OAI OAI.CompactScaleBridge OAI.ConcretePrimeRowBridge OAI.ShortDraftHeckeBridge
open GoldbachRationalPrimeRowAverage
open GoldbachSplitUndampedSample (outsideRow)
open Filter Asymptotics Finset
open scoped Classical ContDiff

noncomputable section

private abbrev Eis := OAI.ActualEisensteinCubic.O

def SplitOutsideMeanSquare {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset (Ideal Eis)) (hLambda : (Ideal.span {goodLambda} : Ideal Eis) ∈ S)
    (W : ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℕ) (Z : ℝ), 1 ≤ Z → 2 * Z ≤ (D : ℝ) →
    ∀ T : Finset Eis,
      (∀ z ∈ T, (Ideal.absNorm (Ideal.span {z}) : ℝ) ≤ Z ^ (1 + 1 / 1000 : ℝ)) →
      (∀ z ∈ T, z ≠ 0) →
      (∑ z ∈ T, ‖outsideRow χ S hLambda W D Z z‖ ^ 2) ≤
        C * Z * Z ^ (1 + 1 / 1000 : ℝ) * Z ^ (8289 / 50000 : ℝ)

private theorem eventually_dense_split_sample :
    ∀ᶠ Z : ℝ in atTop,
      Z ^ (16681 / 100000 : ℝ) ≤ (GoldbachSplitPrimeSample.primes ⌊Z ^ (1001 / 6000 : ℝ)⌋₊).card := by
  have hPower := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1001 / 6000)
  have hCount := hPower.eventually
    (GoldbachSplitPrimeSample.eventually_card_primes_ge_rpow (9999 / 10000) (by norm_num))
  filter_upwards [hCount, eventually_ge_atTop (1 : ℝ)] with Z hCount hZ
  change (Z ^ (1001 / 6000 : ℝ)) ^ (9999 / 10000 : ℝ) ≤ _ at hCount
  rw [← Real.rpow_mul (zero_le_one.trans hZ)] at hCount
  exact (Real.rpow_le_rpow_of_exponent_le hZ (by norm_num)).trans hCount

private theorem dense_sample_mean_square_loss {Z C P : ℝ} (hZ : 1 ≤ Z) (hC : 0 ≤ C)
    (hP : Z ^ (16681 / 100000 : ℝ) ≤ P) :
    Real.sqrt (C * Z * Z ^ (1 + 1 / 1000 : ℝ) * Z ^ (8289 / 50000 : ℝ) / P) ≤
      Real.sqrt C * Z ^ (199997 / 200000 : ℝ) := by
  have hZ₀ := zero_lt_one.trans_le hZ
  have hP₀ : 0 < Z ^ (16681 / 100000 : ℝ) := Real.rpow_pos_of_pos hZ₀ _
  apply (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hP₀ hP)).trans_eq
  have hRewrite : C * Z * Z ^ (1 + 1 / 1000 : ℝ) * Z ^ (8289 / 50000 : ℝ) / Z ^ (16681 / 100000 : ℝ)
      = C * Z ^ (199997 / 100000 : ℝ) := by
    calc
      _ = C * (Z ^ (1 : ℝ) * Z ^ (1 + 1 / 1000 : ℝ) * Z ^ (8289 / 50000 : ℝ) /
          Z ^ (16681 / 100000 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hZ₀, ← Real.rpow_add hZ₀, ← Real.rpow_sub hZ₀]; norm_num
  rw [hRewrite, Real.sqrt_mul hC, Real.sqrt_eq_rpow (Z ^ (199997 / 100000 : ℝ)), ← Real.rpow_mul hZ₀.le]
  congr 1
  norm_num

private theorem compact_weight_bound (W : ℝ → ℂ) (hW : Continuous W)
    (hSupport : ∀ x : ℝ, x ≤ 1 ∨ 2 ≤ x → W x = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖W x‖ ≤ M := by
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := (1 : ℝ)) (b := 2)).bddAbove_image hW.norm.continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (1 : ℝ) 2
  · exact (hM (Set.mem_image_of_mem _ hx)).trans (le_max_right _ _)
  · rw [hSupport x (by
      rcases not_and_or.mp hx with h | h
      · exact Or.inl (le_of_lt (lt_of_not_ge h))
      · exact Or.inr (le_of_lt (lt_of_not_ge h))), norm_zero]
    exact le_max_left _ _

private theorem split_sample_deletion_le {Z M A P : ℝ} {D : ℕ}
    (hZ : 1 ≤ Z) (hM : 0 ≤ M) (hA : 0 ≤ A) (hMass : A ≤ 320 * M * Z)
    (hLog : (Nat.log 2 D : ℝ) ≤ Z ^ (1 / 24 : ℝ)) (hP : Z ^ (1 / 6 : ℝ) ≤ P) :
    (Nat.log 2 D : ℝ) * A / P ≤ 320 * M * Z ^ (199997 / 200000 : ℝ) := by
  have hZ₀ := zero_lt_one.trans_le hZ
  have hP₀ : 0 < Z ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hZ₀ _
  calc
    _ ≤ (Nat.log 2 D : ℝ) * A / Z ^ (1 / 6 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hP₀ hP
    _ ≤ (Z ^ (1 / 24 : ℝ) * (320 * M * Z)) / Z ^ (1 / 6 : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul hLog hMass hA (by positivity)) hP₀.le
    _ = 320 * M * Z ^ (7 / 8 : ℝ) := by
      calc
        _ = 320 * M * (Z ^ (1 / 24 : ℝ) * Z ^ (1 : ℝ) / Z ^ (1 / 6 : ℝ)) := by
          rw [Real.rpow_one]
          ring
        _ = _ := by rw [← Real.rpow_add hZ₀, ← Real.rpow_sub hZ₀]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hZ (by norm_num)) (by positivity)

set_option maxHeartbeats 1100000 in
/-- Split prime sixth-power rows recover the undamped outside-ideal sum from the actual second moment. -/
theorem outside_power_of_split_mean_square {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset (Ideal Eis)) (hLambda : (Ideal.span {goodLambda} : Ideal Eis) ∈ S)
    (W : ℝ → ℂ) (hW : Continuous W)
    (hSupport : ∀ x : ℝ, x ≤ 1 ∨ 2 ≤ x → W x = 0)
    (hMean : SplitOutsideMeanSquare χ S hLambda W) :
    (fun Z : ℝ => OAI.CompactMellinBridge.outsideCompactSum χ S W Z⁻¹) =O[atTop]
      (fun Z : ℝ => Z ^ (199997 / 200000 : ℝ)) := by
  obtain ⟨C, hC, hMoment⟩ := hMean
  obtain ⟨M, hM, hWeight⟩ := compact_weight_bound W hW hSupport
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨Real.sqrt C + 320 * M, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_dense_split_sample,
    eventually_log_two_ceil_le_rpow (show (0 : ℝ) < 1 / 24 by norm_num)] with Z hZ hP hLog
  let K := OAI.ActualEisensteinSieve.K
  have : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
  let B := ⌊Z ^ (1001 / 6000 : ℝ)⌋₊
  let P := GoldbachSplitPrimeSample.primes B
  obtain ⟨gen, hGen, hGenPow, hGenInjective⟩ := GoldbachSplitPrimeSample.exists_split_prime_rows K B
  let g (p : ℕ) : Eis := if h : p ∈ P then gen ⟨p, h⟩ else 1
  let D := 2 * ⌈Z⌉₊
  let F := outsideIdealsUpTo S D
  let Good (p : ℕ) (I : Ideal Eis) := IsCoprime I (Ideal.span {g p})
  let w (I : Ideal Eis) := baseChangeWeight χ I * W ((Ideal.absNorm I : ℝ) / Z)
  let T := P.image (fun p => g p ^ 6)
  let E := C * Z * Z ^ (1 + 1 / 1000 : ℝ) * Z ^ (8289 / 50000 : ℝ)
  have hZ₀ := zero_lt_one.trans_le hZ
  have hPrime (p : ℕ) (hp : p ∈ P) : p.Prime := ((Finset.mem_filter.mp hp).2).1
  have hPpos : 0 < P.card := by
    have hp := (Real.rpow_pos_of_pos hZ₀ (16681 / 100000 : ℝ)).trans_le hP
    exact_mod_cast hp
  have hNorm (p : ℕ) (hp : p ∈ P) : Ideal.absNorm (Ideal.span {g p}) = p := by
    simpa only [g, dite_eq_left hp] using hGen ⟨p, hp⟩
  have hPow (p : ℕ) (hp : p ∈ P) : Ideal.absNorm (Ideal.span {g p ^ 6}) = p ^ 6 := by
    simpa only [g, dite_eq_left hp] using hGenPow ⟨p, hp⟩
  have hInj : Set.InjOn (fun p => g p ^ 6) (P : Set ℕ) := by
    intro p hp p' hp' heq
    have hp₁ : p ∈ P := hp
    have hp₂ : p' ∈ P := hp'
    exact congrArg Subtype.val (hGenInjective (by simpa only [g, dite_eq_left hp₁, dite_eq_left hp₂]
      using heq))
  have hF (I : Ideal Eis) (hI : I ∈ F) : 0 < Ideal.absNorm I ∧ Ideal.absNorm I ≤ D := by
    obtain ⟨h1, h2, _⟩ := mem_outsideIdealsUpTo.mp hI
    exact ⟨h1, h2⟩
  have hBad (p : ℕ) (hp : p ∈ P) (I : Ideal Eis) (_hI : I ∈ F)
      (hn : ¬ Good p I) : p ∣ Ideal.absNorm I :=
    GoldbachSplitPrimeSample.prime_dvd_norm_of_not_coprime (hPrime p hp) I
      (Ideal.span {g p}) (hNorm p hp) hn
  have hRows (z : Eis) (hz : z ∈ T) :
      (Ideal.absNorm (Ideal.span {z}) : ℝ) ≤ Z ^ (1 + 1 / 1000 : ℝ) ∧ z ≠ 0 := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    have hpB : p ≤ B := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hpR := (Nat.cast_le.mpr hpB).trans (Nat.floor_le (Real.rpow_nonneg hZ₀.le (1001 / 6000 : ℝ)))
    constructor
    · rw [hPow p hp, Nat.cast_pow]
      calc
        _ ≤ (Z ^ (1001 / 6000 : ℝ)) ^ (6 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hpR _
        _ = _ := by rw [← Real.rpow_mul_natCast hZ₀.le]; norm_num
    · intro hzero
      have h := hPow p hp
      rw [hzero, Ideal.span_singleton_zero, Ideal.absNorm_bot] at h
      exact (pow_ne_zero _ (hPrime p hp).ne_zero) h.symm
  have hD : 2 * Z ≤ (D : ℝ) := by
    dsimp only [D]
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil Z) (by norm_num)
  have hEnergy : (∑ p ∈ P, ‖∑ I ∈ F.filter (Good p), w I‖ ^ 2) ≤ E := by
    calc
      _ = ∑ p ∈ P, ‖outsideRow χ S hLambda W D Z (g p ^ 6)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro p _
        rw [outsideRow, GoldbachSixthProbeMask.idealRowSum_sixth_eq_coprime_sum]
      _ = ∑ z ∈ T, ‖outsideRow χ S hLambda W D Z z‖ ^ 2 := by
        dsimp only [T]
        rw [Finset.sum_image hInj]
      _ ≤ _ := hMoment D Z hZ hD T (fun z hz => (hRows z hz).1) (fun z hz => (hRows z hz).2)
  have hAvg := norm_sum_le_prime_sample_mean F P hPrime hPpos Ideal.absNorm D hF
    Good hBad w E hEnergy
  have hDsmall : (D : ℝ) ≤ 4 * Z := by
    dsimp [D]
    push_cast
    linarith [Nat.ceil_lt_add_one hZ₀.le]
  have hCard : (F.card : ℝ) ≤ 320 * Z := by
    have h : (F.card : ℝ) ≤ ((64 * (D + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (outsideIdealsUpTo_card_le S D)
    push_cast at h
    linarith
  have hMass : (∑ I ∈ F, ‖w I‖) ≤ 320 * M * Z := calc
    _ ≤ ∑ _I ∈ F, M := by
      apply Finset.sum_le_sum
      intro I _
      change ‖baseChangeWeight χ I * W ((Ideal.absNorm I : ℝ) / Z)‖ ≤ M
      rw [norm_mul]
      simpa only [one_mul] using
        mul_le_mul (baseChangeWeight_norm_le_one χ I) (hWeight _) (norm_nonneg _)
          (show (0 : ℝ) ≤ 1 by norm_num)
    _ = (F.card : ℝ) * M := by simp
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hCard hM]
  have hRoot := dense_sample_mean_square_loss hZ hC hP
  have hPbase : Z ^ (1 / 6 : ℝ) ≤ (P.card : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hZ (show (1 / 6 : ℝ) ≤ 16681 / 100000 by norm_num)).trans hP
  have hError := split_sample_deletion_le hZ hM (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    hMass hLog hPbase
  change ‖OAI.CompactMellinBridge.outsideCompactSum χ S W Z⁻¹‖ ≤ _
  rw [← realCompactOutsideSum_eq_outsideCompactSum χ S W Z hZ₀
    (fun x hx => hSupport x (Or.inr hx)), Real.norm_of_nonneg (Real.rpow_nonneg hZ₀.le _)]
  change ‖∑ I ∈ F, w I‖ ≤ _
  exact hAvg.trans ((add_le_add hRoot hError).trans_eq (by ring))

theorem nonvanishing_of_split_mean_square {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (S : Finset (Ideal Eis)) (hS : ∀ P ∈ S, Prime P)
    (hLambda : (Ideal.span {goodLambda} : Ideal Eis) ∈ S)
    (z : ℂ) (hz : (199997 / 200000 : ℝ) < z.re)
    (hMean : SplitOutsideMeanSquare χ S hLambda (GoldbachCompactMellin.weight z)) :
    χ.LFunction z ≠ 0 := by
  apply GoldbachUndampedEulerBridge.nonvanishing_of_outside_bound χ hχ S hS
    (199997 / 200000) (by norm_num) z hz
  exact outside_power_of_split_mean_square χ S hLambda _
    (GoldbachCompactMellin.weight_smooth z).continuous
    (GoldbachCompactMellin.weight_support z) hMean

end

#print axioms nonvanishing_of_split_mean_square

end GoldbachSmallSigmaSplitSample
