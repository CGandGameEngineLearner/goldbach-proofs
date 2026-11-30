import GbUnitRowLargeCompletedCubes

namespace GoldbachUnitRowLongRefinement

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion
open OAI.CubicEisenstein hiding O
open OAI.CanonicalQuadraticSieve (fixedBadPrimes)
open OAI.CompletedGauss hiding O
open OAI.IdealMobiusDivisorSum (idealDivisors mem_idealDivisors)
open OAI.SecondPassArithmetic (firstFrequencyDisk mem_firstFrequencyDisk)
open GoldbachSexticDirectDetector
open scoped Classical BigOperators ComplexConjugate

noncomputable section
local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

/-- An ideal of norm n contains n, so an entire norm fibre can be counted among
the divisors of the single principal ideal (n). -/
private theorem norm_fibre_small_power (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ), 0 ≤ L → ∀ cols : Finset Id,
      (∀ I ∈ cols, I ≠ ⊥) → (∀ I ∈ cols, N[I] ≤ L) → ∀ n : ℕ,
      (((cols.filter fun J => J.absNorm = n).card : ℕ) : ℝ) ≤ C * L ^ ε := by
  obtain ⟨C, hC, hDiv⟩ := OAI.IdealDivisorBound.ideal_divisor_small_power (ε / 2) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro L hL₀ cols hNZ hL n
  let s := cols.filter fun J => J.absNorm = n
  by_cases hEmpty : s = ∅
  · change (s.card : ℝ) ≤ _
    rw [hEmpty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hC.le (Real.rpow_nonneg hL₀ _)
  obtain ⟨I, hI⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
  obtain ⟨hIc, hIN⟩ := Finset.mem_filter.mp hI
  have hn : 0 < n := by
    rw [← hIN]
    exact Nat.pos_of_ne_zero (fun h => hNZ I hIc (Ideal.absNorm_eq_zero_iff.mp h))
  let A := Ideal.span ({(n : O)} : Set O)
  have hA : A ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hn.ne')
  have hSub : s ⊆ idealDivisors A := by
    intro J hJ
    have hJN := (Finset.mem_filter.mp hJ).2
    apply (mem_idealDivisors hA).mpr
    apply Ideal.dvd_iff_le.mpr
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [← hJN]
    exact Ideal.absNorm_mem J
  have hN : N[A] = (n : ℝ) ^ 2 := by
    unfold A
    rw [← ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span, map_natCast, Complex.norm_natCast]
  have hPow : N[A] ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [hN, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    norm_num
    ring
  have hnL : (n : ℝ) ≤ L := hIN ▸ hL I hIc
  calc
    _ ≤ ((idealDivisors A).card : ℝ) := by exact_mod_cast Finset.card_le_card hSub
    _ ≤ C * N[A] ^ (ε / 2) := hDiv A hA
    _ = C * (n : ℝ) ^ ε := by rw [hPow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hnL hε.le) hC.le

def nearNormColumns (cols : Finset Id) (d : ℕ) (I : Id) : Finset Id :=
  cols.filter fun J => I.absNorm - d ≤ J.absNorm ∧ J.absNorm ≤ I.absNorm + d

private theorem near_norm_columns_card (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ), 0 ≤ L → ∀ cols : Finset Id,
      (∀ I ∈ cols, I ≠ ⊥) → (∀ I ∈ cols, N[I] ≤ L) → ∀ (d : ℕ) (I : Id),
      ((nearNormColumns cols d I).card : ℝ) ≤ ((2*d+1 : ℕ) : ℝ) * (C * L ^ ε) := by
  obtain ⟨C, hC, hFibre⟩ := norm_fibre_small_power ε hε
  refine ⟨C, hC, ?_⟩
  intro L hL₀ cols hNZ hN d I
  let s := nearNormColumns cols d I
  let t := Finset.Icc (I.absNorm - d) (I.absNorm + d)
  have hMaps : (s : Set Id).MapsTo Ideal.absNorm t := by
    intro J hJ
    exact Finset.mem_Icc.mpr (Finset.mem_filter.mp (show J ∈ s from hJ)).2
  have hCount := Finset.card_eq_sum_card_fiberwise hMaps
  have hCard : (t.card : ℝ) ≤ ((2*d+1 : ℕ) : ℝ) := by
    exact_mod_cast (show t.card ≤ 2*d+1 by unfold t; rw [Nat.card_Icc]; omega)
  change (s.card : ℝ) ≤ _
  rw [hCount, Nat.cast_sum]
  calc
    _ ≤ ∑ _n ∈ t, C * L ^ ε := by
      apply Finset.sum_le_sum
      intro n hn
      have hSub : (s.filter fun J => J.absNorm = n) ⊆ (cols.filter fun J => J.absNorm = n) := by
        intro J hJ
        obtain ⟨hJs, hJn⟩ := Finset.mem_filter.mp hJ
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hJs).1, hJn⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hSub)).trans (hFibre L hL₀ cols hNZ hN n)
    _ = (t.card : ℝ) * (C * L ^ ε) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCard (mul_nonneg hC.le (Real.rpow_nonneg hL₀ _))

def outsideNormNearGram (S : Finset Id) (D : ℕ) (Ψ : O →* ℂ) (m f z : O)
    (W : ℝ → ℂ) (b X : ℝ) (d : ℕ) : ℂ :=
  let cols := outsideColumns S D b X
  let a (I : Id) := idealRowHom z I * outsideCoefficient S Ψ m f W X I
  (X : ℂ)⁻¹ * ∑ I ∈ cols, ∑ J ∈ nearNormColumns cols d I, a I * conj (a J)

/-- The near-norm part of the actual unit-cube Gram sum, uniformly in its row. -/
theorem outside_norm_near_gram_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset Id) (D : ℕ) (_hbad : fixedBadPrimes ⊆ S),
      ∀ (Ψ : O →* ℂ), (∀ v, ‖Ψ v‖ ≤ 1) → ∀ (m f z : O) (W : ℝ → ℂ) (b X M : ℝ),
      0 < X → 1 ≤ b * X → 0 ≤ M → (∀ t, ‖W t‖ ≤ M) → ∀ d : ℕ,
      ‖outsideNormNearGram S D Ψ m f z W b X d‖ ≤
        C * b * M ^ 2 * ((2*d+1 : ℕ) : ℝ) * (b * X) ^ ε := by
  obtain ⟨C, hC, hNear⟩ := near_norm_columns_card ε hε
  refine ⟨128 * C, by positivity, ?_⟩
  intro S D hbad Ψ hΨ m f z W b X M hX hBX hM hWM d
  let L := b * X
  have hL₀ : 0 ≤ L := zero_le_one.trans hBX
  let cols := outsideColumns S D b X
  let a (I : Id) := idealRowHom z I * outsideCoefficient S Ψ m f W X I
  have hCap : outsideColumnCap b X = L := max_eq_right hBX
  have hAd (I : Id) (hI : I ∈ cols) := OAI.InitialMeanSquare.outsideSquarefree_admissible S D hbad I
    (Finset.mem_filter.mp hI).1
  have hNZ (I : Id) (hI : I ∈ cols) : I ≠ ⊥ := (hAd I hI).1
  have hCols (I : Id) (hI : I ∈ cols) : N[I] ≤ L :=
    ((Finset.mem_filter.mp hI).2 : N[I] ≤ outsideColumnCap b X).trans_eq hCap
  have ha (I : Id) (hI : I ∈ cols) : ‖a I‖ ≤ M := by
    unfold a outsideCoefficient columnWeight
    rw [norm_mul, norm_mul, norm_mul, norm_squarefreeGaussCoefficient_of_admissible (hAd I hI), one_mul]
    refine (mul_le_of_le_one_left (by positivity) (idealRowHom_norm _ _)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (rowTwist_norm Ψ hΨ _ _ _ _)).trans (hWM _)
  have hCount := OAI.DescentFiberCost.finite_ideal_count_real cols L hBX hNZ hCols
  let B := ((2*d+1 : ℕ) : ℝ) * (C * L ^ ε)
  have hB : 0 ≤ B := by unfold B; positivity
  have hEach (I : Id) (hI : I ∈ cols) :
      ‖∑ J ∈ nearNormColumns cols d I, a I * conj (a J)‖ ≤ B * M ^ 2 := by
    calc
      _ ≤ ∑ J ∈ nearNormColumns cols d I, ‖a I * conj (a J)‖ := norm_sum_le _ _
      _ ≤ ∑ _J ∈ nearNormColumns cols d I, M ^ 2 := by
        apply Finset.sum_le_sum
        intro J hJ
        have hJc := (Finset.mem_filter.mp hJ).1
        rw [norm_mul, Complex.norm_conj, pow_two]
        exact mul_le_mul (ha I hI) (ha J hJc) (norm_nonneg _) hM
      _ = ((nearNormColumns cols d I).card : ℝ) * M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hNear L hL₀ cols hNZ hCols d I) (sq_nonneg _)
  have hSum : ‖∑ I ∈ cols, ∑ J ∈ nearNormColumns cols d I, a I * conj (a J)‖ ≤
      (128 * L) * (B * M ^ 2) := by
    calc
      _ ≤ ∑ I ∈ cols, ‖∑ J ∈ nearNormColumns cols d I, a I * conj (a J)‖ := norm_sum_le _ _
      _ ≤ ∑ _I ∈ cols, B * M ^ 2 := Finset.sum_le_sum hEach
      _ = (cols.card : ℝ) * (B * M ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCount (by positivity)
  unfold outsideNormNearGram
  change ‖(X : ℂ)⁻¹ * (∑ I ∈ cols, ∑ J ∈ nearNormColumns cols d I, a I * conj (a J))‖ ≤ _
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hX.le]
  exact (mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr hX.le)).trans_eq (by
    unfold B L
    field_simp [hX.ne'])

def outsideNormFarGram (S : Finset Id) (D : ℕ) (Ψ : O →* ℂ) (m f z : O)
    (W : ℝ → ℂ) (b X : ℝ) (d : ℕ) : ℂ :=
  let cols := outsideColumns S D b X
  let a (I : Id) := idealRowHom z I * outsideCoefficient S Ψ m f W X I
  (X : ℂ)⁻¹ * ∑ I ∈ cols, ∑ J ∈ cols \ nearNormColumns cols d I, a I * conj (a J)

/-- The close and separated norm pairs form the exact Gram expansion of the unit cube. -/
theorem unit_cube_norm_sq_eq_near_add_far
    (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S)
    (hSp : ∀ P ∈ S, Prime P) (Ψ : O →* ℂ) (m f z : O) (W : ℝ → ℂ)
    (b Y : ℝ) (hY : 0 < Y) (hW : ∀ t, W t ≠ 0 → t ≤ b) (hD : b * Y ≤ D) (d : ℕ) :
    ‖cubeWeight (rowTwist Ψ (m * excludedGenerator S) f z) (1 : Id) *
      GoldbachSexticCompletedRowSplit.normalizedCubeRow S D hbad Ψ m f z W Y 1‖ ^ 2 =
      (outsideNormNearGram S D Ψ m f z W b Y d + outsideNormFarGram S D Ψ m f z W b Y d).re := by
  let cols := outsideColumns S D b Y
  let a (I : Id) := idealRowHom z I * outsideCoefficient S Ψ m f W Y I
  let A := ∑ I ∈ cols, a I
  have hGram : outsideNormNearGram S D Ψ m f z W b Y d + outsideNormFarGram S D Ψ m f z W b Y d =
      (Y : ℂ)⁻¹ * (A * conj A) := by
    unfold outsideNormNearGram outsideNormFarGram
    rw [← mul_add]
    congr 1
    change (∑ I ∈ cols, ∑ J ∈ nearNormColumns cols d I, a I * conj (a J)) +
      (∑ I ∈ cols, ∑ J ∈ cols \ nearNormColumns cols d I, a I * conj (a J)) = _
    unfold A
    rw [← Finset.sum_add_distrib, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro I _
    rw [Finset.mul_sum, add_comm]
    exact Finset.sum_sdiff (Finset.filter_subset _ _)
  rw [unit_cube_operator_eq S D hbad hSp Ψ m f z W b Y hY hW hD, hGram]
  change ‖(Real.sqrt Y : ℂ)⁻¹ * A‖ ^ 2 = ((Y : ℂ)⁻¹ * (A * conj A)).re
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, inv_pow, Real.sq_sqrt hY.le, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- In the retuned window, close norm pairs with gap up to Z^(4/25) satisfy
the long-column energy budget on the entire nonzero row disk. -/
theorem unit_cube_near_norm_gram_disk_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset Id) (D : ℕ) (_hbad : fixedBadPrimes ⊆ S),
      ∀ (Ψ : O →* ℂ), (∀ v, ‖Ψ v‖ ≤ 1) → ∀ (m f : O) (W : ℝ → ℂ) (b Y M Z k r : ℝ),
      0 < Y → 1 ≤ b * Y → b * Y ≤ Z ^ (2 : ℕ) → 0 ≤ M → (∀ t, ‖W t‖ ≤ M) →
      1 ≤ Z → 0 ≤ k → 0 ≤ r → k + 2*r ≤ 99901 / 100000 →
      ∀ (d : ℕ), (d : ℝ) ≤ Z ^ (4 / 25 : ℝ) →
      ∀ rows : Finset O, rows ⊆ (firstFrequencyDisk (Z ^ k)).erase 0 →
      (∑ z ∈ rows, ‖outsideNormNearGram S D Ψ m f z W b Y d‖) ≤
        C * b * M ^ 2 * Z ^ (1 - r + 663 / 4000) := by
  obtain ⟨C, hC, hB⟩ := outside_norm_near_gram_bound (1 / 1000000) (by norm_num)
  refine ⟨384 * C, by positivity, ?_⟩
  intro S D hbad Ψ hΨ m f W b Y M Z k r hY hBY hBYcap hM hWM hZ hk hr hRow d hd rows hs
  have hb : 0 < b := pos_of_mul_pos_left (zero_lt_one.trans_le hBY) hY.le
  have hz := zero_lt_one.trans_le hZ
  have hK : 1 ≤ Z ^ k := Real.one_le_rpow hZ hk
  have hRows : rows ⊆ OAI.SixthPowerAverage.averagingRows (Z ^ k) := by
    intro z hz'
    obtain ⟨hz0, hDisk⟩ := Finset.mem_erase.mp (hs hz')
    exact (OAI.SixthPowerAverage.mem_averagingRows (zero_le_one.trans hK)).mpr
      ⟨hz0, (mem_firstFrequencyDisk _ _).mp hDisk⟩
  have hCard : (rows.card : ℝ) ≤ 128 * Z ^ k :=
    (Nat.cast_le.mpr (Finset.card_le_card hRows)).trans (OAI.SixthPowerAverage.averagingRows_card _ hK)
  have hDcap : ((2*d+1 : ℕ) : ℝ) ≤ 3 * Z ^ (4 / 25 : ℝ) := by
    push_cast
    linarith only [hd, Real.one_le_rpow hZ (by norm_num : 0 ≤ (4 / 25 : ℝ))]
  have hLcap : (b * Y) ^ (1 / 1000000 : ℝ) ≤ Z ^ (1 / 500000 : ℝ) := by
    refine (Real.rpow_le_rpow (zero_le_one.trans hBY) hBYcap (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
    norm_num
  have hE : k + 4 / 25 + 1 / 500000 ≤ 1 - r + 663 / 4000 := by
    linarith only [hr,hRow]
  calc
    _ ≤ ∑ _z ∈ rows, C * b * M ^ 2 * ((2*d+1 : ℕ) : ℝ) * (b * Y) ^ (1 / 1000000 : ℝ) :=
      Finset.sum_le_sum (fun z _ => hB S D hbad Ψ hΨ m f z W b Y M hY hBY hM hWM d)
    _ = (rows.card : ℝ) * (C * b * M ^ 2 * ((2*d+1 : ℕ) : ℝ) * (b * Y) ^ (1 / 1000000 : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (128 * Z ^ k) * (C * b * M ^ 2 * (3 * Z ^ (4 / 25 : ℝ)) * Z ^ (1 / 500000 : ℝ)) := by
      gcongr
    _ = 384 * C * b * M ^ 2 * Z ^ (k + 4 / 25 + 1 / 500000) := by
      rw [Real.rpow_add hz, Real.rpow_add hz]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ hE) (by positivity)

#print axioms outside_norm_near_gram_bound
#print axioms unit_cube_norm_sq_eq_near_add_far
#print axioms unit_cube_near_norm_gram_disk_bound

end
end GoldbachUnitRowLongRefinement
