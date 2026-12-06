import GbActualSixthMoebiusSaving

namespace GoldbachMovingMaskMoebiusSaving

open OAI OAI.SixthPowerAverage
open OAI.CanonicalRowCompletion (reflectionExcludedPrimes reflectionExcludedPrimes_prime)
open OAI.ConcretePrimeRowBridge (outsideIdealsUpTo)
open OAI.ShortDraftHeckeBridge (baseChangeWeight)
open OAI.IdealMobiusDivisorSum (primeSupport)
open scoped Classical BigOperators ContDiff

local notation "Eis" => OAI.ActualEisensteinCubic.O
local notation "Id" => Ideal Eis

noncomputable def compactSum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset Id) (W : ℝ → ℂ) (Y : ℝ) : ℂ :=
  ∑' n : ℕ, weightedCoeff χ S n * W ((n : ℝ)/Y)

theorem weighted_moebius_mul {q : ℕ} (χ : DirichletCharacter ℂ q)
    (I J : Id) (h : IsRelPrime I J) : weightedMoebius χ (I*J) = weightedMoebius χ I * weightedMoebius χ J := by
  by_cases hi : I = 0
  · subst I
    simp only [zero_mul, weightedMoebius_zero]
  by_cases hj : J = 0
  · subst J
    simp only [mul_zero, weightedMoebius_zero]
  have hdis : Disjoint (primeSupport I) (primeSupport J) := by
    apply Finset.disjoint_left.mpr
    intro P hpI hpJ
    have hmI := Multiset.mem_toFinset.mp hpI
    have hmJ := Multiset.mem_toFinset.mp hpJ
    have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hmI
    exact hp.not_isUnit (h (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmI)
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmJ))
  have he : totientDensity (I*J) = totientDensity I * totientDensity J := by
    have hsupport : primeSupport (I*J) = primeSupport I ∪ primeSupport J := by
      simp only [primeSupport, UniqueFactorizationMonoid.normalizedFactors_mul hi hj, Multiset.toFinset_add]
    simp only [totientDensity, hsupport, Finset.prod_union hdis]
  rw [weightedMoebius, OAI.ShortDraftHeckeBridge.baseChangeWeight_mul_of_isRelPrime χ I J h, he]
  unfold weightedMoebius
  ring

private theorem compact_sum_insert {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset Id) (hS : ∀ P ∈ S, Prime P) (P : Id) (hP : Prime P) (hPS : P ∉ S)
    (W : ℝ → ℂ) (b : ℝ) (hW : ∀ x, W x ≠ 0 → x ≤ b) {Y : ℝ} (hY : 0 < Y) :
    compactSum χ S W Y = compactSum χ (insert P S) W Y +
      weightedMoebius χ P * compactSum χ (insert P S) W (Y / (Ideal.absNorm P : ℝ)) := by
  let N := Ideal.absNorm P
  have hN : 0 < N := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hP.ne_zero)
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hY' : 0 < Y/(N:ℝ) := div_pos hY hNp
  have hbase := (weightedCoeff_hasSum χ (insert P S) W b Y hY hW _ (Nat.le_ceil _)).summable
  have hscale := (weightedCoeff_hasSum χ (insert P S) W b _ hY' hW _ (Nat.le_ceil _)).summable
  have harg (n : ℕ) : ((N*n : ℕ) : ℝ)/Y = (n:ℝ)/(Y/(N:ℝ)) := by
    rw [Nat.cast_mul, div_div_eq_mul_div, mul_comm (N:ℝ)]
  have hshift : Summable (fun n : ℕ => weightedCoeff χ (insert P S) n * W (((N*n : ℕ) : ℝ)/Y)) := by
    simp only [harg]
    exact hscale
  have hcoeff (n : ℕ) : weightedCoeff χ S n = weightedCoeff χ (insert P S) n +
        if N ∣ n then weightedMoebius χ P * weightedCoeff χ (insert P S) (n/N) else 0 :=
    FiniteSFactor.restore_insert_prime S hS P hP hPS (weightedMoebius χ)
      (fun I hI => by
        rw [weightedMoebius, OAI.ShortDraftHeckeBridge.baseChangeWeight_zero_of_not_squarefree χ I hI, zero_mul])
      (weighted_moebius_mul χ) n
  simpa only [compactSum, harg] using FiniteEulerRestoration.tsum_restore_one_prime hN
    (weightedMoebius χ P) (weightedCoeff χ S) (weightedCoeff χ (insert P S))
    (fun n : ℕ => W ((n:ℝ)/Y)) hcoeff hbase hshift

private theorem compact_sum_zero {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset Id) (W : ℝ → ℂ) (b : ℝ) (hW : ∀ x, W x ≠ 0 → x ≤ b)
    {Y : ℝ} (hY : 0 < Y) (hsmall : b*Y < 1) : compactSum χ S W Y = 0 := by
  unfold compactSum
  have hz (n : ℕ) : weightedCoeff χ S n * W ((n:ℝ)/Y) = 0 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hw : W ((n:ℝ)/Y) = 0 := by
      by_contra hc
      have h := (div_le_iff₀ hY).mp (hW _ hc)
      linarith only [h,hsmall,hn1]
    rw [hw, mul_zero]
  simp_rw [hz, tsum_zero]

private theorem prime_scale_rpow_le {N σ Y : ℝ} (hN : 2 ≤ N) (hσ : 1/2 ≤ σ) (hY : 0 < Y) :
    (Y/N)^σ ≤ (3/4)*Y^σ := by
  have hn : 0 < N := by linarith only [hN]
  have hs : (4/3:ℝ) ≤ (2:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hLower : (4/3:ℝ) ≤ N^σ := hs.trans <|
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ).trans
      (Real.rpow_le_rpow (by norm_num) hN (by linarith only [hσ]))
  rw [Real.div_rpow hY.le hn.le]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hn _)).mpr
  calc
    _ = ((3/4:ℝ)*Y^σ)*(4/3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLower (by positivity)

private theorem insert_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset Id) (hS : ∀ P ∈ S, Prime P) (P : Id) (hP : Prime P) (hPS : P ∉ S)
    (W : ℝ → ℂ) {b C σ : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C) (hσ : 1/2 ≤ σ)
    (hW : ∀ x, W x ≠ 0 → x ≤ b)
    (hbase : ∀ Y : ℝ, 0 < Y → ‖compactSum χ S W Y‖ ≤ C*Y^σ) :
    ∀ Y : ℝ, 0 < Y → ‖compactSum χ (insert P S) W Y‖ ≤ (4*C)*Y^σ := by
  let N : ℝ := Ideal.absNorm P
  have hN : 2 ≤ N := by
    have h0 : Ideal.absNorm P ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hP.ne_zero
    have h1 : Ideal.absNorm P ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr (Ideal.isPrime_of_prime hP).ne_top
    change 2 ≤ (Ideal.absNorm P : ℝ)
    exact_mod_cast (show 2 ≤ Ideal.absNorm P by omega)
  have hNp : 0 < N := by linarith only [hN]
  have H (d : ℕ) : ∀ Y : ℝ, 0 < Y → ⌊b*Y⌋₊ = d →
      ‖compactSum χ (insert P S) W Y‖ ≤ (4*C)*Y^σ := by
    induction d using Nat.strong_induction_on with
    | ind d prev =>
      intro Y hY hd
      by_cases hs : b*Y < 1
      · rw [compact_sum_zero χ (insert P S) W b hW hY hs, norm_zero]
        positivity
      have hdNat : 1 ≤ d := by rw [← hd]; exact (Nat.one_le_floor_iff _).mpr (le_of_not_gt hs)
      have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hdNat
      have hlt : ⌊b*(Y/N)⌋₊ < d := by
        have hlt' := Nat.lt_floor_add_one (b*Y)
        rw [hd] at hlt'
        apply (Nat.floor_lt' (ne_of_gt (zero_lt_one.trans_le hdNat))).mpr
        rw [← mul_div_assoc, div_lt_iff₀ hNp]
        exact hlt'.trans_le (by nlinarith only [hd1, hN, mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hN)])
      have hrec := prev _ hlt (Y/N) (div_pos hY hNp) rfl
      have he := compact_sum_insert χ S hS P hP hPS W b hW hY
      have he' : compactSum χ (insert P S) W Y = compactSum χ S W Y -
          weightedMoebius χ P * compactSum χ (insert P S) W (Y/N) := by
        rw [he, add_sub_cancel_right]
      calc
        _ ≤ ‖compactSum χ S W Y‖ + ‖weightedMoebius χ P * compactSum χ (insert P S) W (Y/N)‖ := by
          rw [he']; exact norm_sub_le _ _
        _ ≤ C*Y^σ + (4*C)*(Y/N)^σ := by
          rw [norm_mul]
          exact add_le_add (hbase Y hY)
            ((mul_le_of_le_one_left (norm_nonneg _) (weightedMoebius_norm_le_one χ P)).trans hrec)
        _ ≤ C*Y^σ + (4*C)*((3/4)*Y^σ) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (prime_scale_rpow_le hN hσ hY)
            (show 0 ≤ 4*C by positivity))
        _ = _ := by ring
  intro Y hY
  exact H _ Y hY rfl

private theorem union_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset Id) (hS : ∀ P ∈ S, Prime P) (W : ℝ → ℂ) {b C σ : ℝ}
    (hb : 0 ≤ b) (hC : 0 ≤ C) (hσ : 1/2 ≤ σ) (hW : ∀ x, W x ≠ 0 → x ≤ b)
    (hbase : ∀ Y : ℝ, 0 < Y → ‖compactSum χ S W Y‖ ≤ C*Y^σ) :
    ∀ T : Finset Id, (∀ P ∈ T, Prime P) → ∀ Y : ℝ, 0 < Y →
      ‖compactSum χ (T∪S) W Y‖ ≤ (4:ℝ)^T.card*C*Y^σ := by
  intro T
  induction T using Finset.induction_on with
  | empty => simpa using (fun _ : (∀ P ∈ (∅ : Finset Id), Prime P) => hbase)
  | @insert P T hnot ih =>
    intro hT Y hY
    have hpr := hT _ (Finset.mem_insert_self _ _)
    have hT' (Q : Id) (hQ : Q ∈ T) := hT Q (Finset.mem_insert_of_mem hQ)
    have hTS (Q : Id) (hQ : Q ∈ T∪S) := (Finset.mem_union.mp hQ).elim (hT' Q) (hS Q)
    have hsub := ih hT'
    rw [Finset.card_insert_of_notMem hnot, Finset.insert_union, pow_succ]
    by_cases hmem : P ∈ T∪S
    · rw [Finset.insert_eq_of_mem hmem]
      apply (hsub Y hY).trans
      have h : 0 ≤ (4:ℝ)^T.card*C*Y^σ := by positivity
      linarith only [h]
    · have h := insert_bound χ (T∪S) hTS P hpr hmem W hb (by positivity) hσ hW hsub Y hY
      exact h.trans_eq (by ring)

/-- Inserting the prime support of a moving ideal costs only an arbitrarily small power of its norm. -/
theorem moving_mask_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset Id) (hS : ∀ P ∈ S, Prime P) (W : ℝ → ℂ) {b C σ : ℝ}
    (hb : 0 ≤ b) (hC : 0 < C) (hσ : 1/2 ≤ σ) (hW : ∀ x, W x ≠ 0 → x ≤ b)
    (hbase : ∀ Y : ℝ, 0 < Y → ‖compactSum χ S W Y‖ ≤ C*Y^σ) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (M : Id), M ≠ 0 → ∀ Y : ℝ, 0 < Y →
      ‖compactSum χ (primeSupport M∪S) W Y‖ ≤ D * (Ideal.absNorm M : ℝ)^ε * Y^σ := by
  obtain ⟨A,hA,hA'⟩ := OAI.SquarefreeDivisorBound.prime_support_subsets_bound (ε/2) (by positivity)
  refine ⟨A^2*C, by positivity, ?_⟩
  intro M hM Y hY
  have hPr (P : Id) (hP : P ∈ primeSupport M) : Prime P :=
    UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  have h := union_bound χ S hS W hb hC.le hσ hW hbase (primeSupport M) hPr Y hY
  apply h.trans
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (2:ℝ)^(primeSupport M).card) (hA' M hM) 2
  have hp : (((Ideal.absNorm M : ℝ)^(ε/2))^2) = (Ideal.absNorm M : ℝ)^ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    norm_num
  have hfour : ((2:ℝ)^(primeSupport M).card)^2 = (4:ℝ)^(primeSupport M).card := by
    rw [← pow_mul, Nat.mul_comm (primeSupport M).card 2, pow_mul]
    norm_num
  rw [hfour, mul_pow, hp] at hs
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hC.le)
    (Real.rpow_nonneg hY.le σ)
  exact ht.trans_eq (by ring)

#print axioms moving_mask_bound

set_option maxHeartbeats 700000 in
/-- The actual fixed-label estimate is uniform over additional moving coprimality masks. -/
theorem actual_moving_mask_bound (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℝ → ℂ) (a b δ ε : ℝ) (ha : 0 < a) (hb : 1 ≤ b)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : Id), M ≠ 0 → ∀ (D : ℕ) (Y : ℝ), 1 ≤ Y → b*Y ≤ D →
      ‖∑ I ∈ outsideIdealsUpTo (primeSupport M ∪ reflectionExcludedPrimes q) D,
        baseChangeWeight χ I * W ((Ideal.absNorm I : ℝ)/Y) * totientDensity I‖ ≤
      C * (Ideal.absNorm M : ℝ)^ε * Y^((23:ℝ)/24+δ) := by
  let S := reflectionExcludedPrimes q
  let σ : ℝ := 23/24+δ
  have hσ : 1/2 ≤ σ := by dsimp only [σ]; linarith only [hδ]
  have hσ₀ := (show (0:ℝ) ≤ 1/2 by norm_num).trans hσ
  have hbpos := zero_lt_one.trans_le hb
  have hWs (x : ℝ) (hx : W x ≠ 0) : x ≤ b := (hs hx).2
  obtain ⟨C,hC,hbase⟩ := GoldbachActualSixthMoebiusSaving.actual_outside_totient_moebius_bound
    q χ W a b δ ha hs hW hδ
  have hcs : HasCompactSupport W := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  obtain ⟨A,hA⟩ := hcs.exists_bound_of_continuous hW.continuous
  have hA₀ : 0 ≤ A := (norm_nonneg (W 0)).trans (hA 0)
  let R := (outsideIdealsUpTo S ⌈b⌉₊).card
  let B := C+(R:ℝ)*A*b^σ
  have hB : 0 < B := by dsimp only [B]; positivity
  have hBase' (Y : ℝ) (hY : 0 < Y) : ‖compactSum χ S W Y‖ ≤ B*Y^σ := by
    by_cases hLarge : 1 ≤ Y
    · let D := ⌈b*Y⌉₊
      change ‖(∑' n, weightedCoeff χ S n * W ((n:ℝ)/Y))‖ ≤ _
      rw [(weightedCoeff_hasSum χ S W b Y hY hWs D (Nat.le_ceil _)).tsum_eq]
      refine (hbase D Y hLarge (Nat.le_ceil _)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hY.le _)
      exact le_add_of_nonneg_right (by positivity)
    by_cases hSmall : b*Y < 1
    · rw [compact_sum_zero χ S W b hWs hY hSmall, norm_zero]
      positivity
    · have hwide : b*Y ≤ (⌈b⌉₊:ℝ) :=
        (mul_le_of_le_one_right hbpos.le (le_of_not_ge hLarge)).trans (Nat.le_ceil b)
      change ‖(∑' n, weightedCoeff χ S n * W ((n:ℝ)/Y))‖ ≤ _
      rw [(weightedCoeff_hasSum χ S W b Y hY hWs _ hwide).tsum_eq]
      have hcoeff (I : Id) :
          ‖baseChangeWeight χ I * W ((Ideal.absNorm I : ℝ)/Y) * totientDensity I‖ ≤ A := by
        rw [norm_mul, norm_mul]
        refine (mul_le_of_le_one_right (by positivity) (totientDensity_norm_le_one I)).trans ?_
        exact (mul_le_of_le_one_left (norm_nonneg _) (OAI.ConcretePrimeRowBridge.baseChangeWeight_norm_le_one χ I)).trans (hA _)
      have hp : 1 ≤ b^σ*Y^σ := by
        rw [← Real.mul_rpow hbpos.le hY.le]
        exact Real.one_le_rpow (le_of_not_gt hSmall) hσ₀
      calc
        _ ≤ (R:ℝ)*A := (norm_sum_le _ _).trans <| by
          simpa only [R, Finset.sum_const, nsmul_eq_mul] using
            Finset.sum_le_sum (fun I (_ : I ∈ outsideIdealsUpTo S ⌈b⌉₊) => hcoeff I)
        _ ≤ (R:ℝ)*A*(b^σ*Y^σ) := le_mul_of_one_le_right (by positivity) hp
        _ ≤ B*Y^σ := by
          have hh : (R:ℝ)*A*b^σ ≤ B := le_add_of_nonneg_left hC.le
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hY.le _)
  obtain ⟨D,hD,hD'⟩ := moving_mask_bound χ S (reflectionExcludedPrimes_prime q) W hbpos.le hB hσ hWs hBase' ε hε
  refine ⟨D,hD,?_⟩
  intro M hM d Y hY hYd
  have hYp := zero_lt_one.trans_le hY
  have h := hD' M hM Y hYp
  change ‖(∑' n, weightedCoeff χ (primeSupport M∪S) n * W ((n:ℝ)/Y))‖ ≤ _ at h
  rw [(weightedCoeff_hasSum χ (primeSupport M∪S) W b Y hYp hWs d hYd).tsum_eq] at h
  exact h

#print axioms actual_moving_mask_bound

end GoldbachMovingMaskMoebiusSaving
