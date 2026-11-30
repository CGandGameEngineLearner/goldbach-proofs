import GbSexticBandSum
import GbSexticGlobalBandPartition
import GbSexticUnitBandBound

open scoped BigOperators Classical SchwartzMap
open GoldbachSexticBandKernel (Id bandKernel exists_unit_band_abs_sum_le exists_unit_band_weighted_abs_sum_le)
open GoldbachSexticBandSum GoldbachSexticPhaseBins GoldbachSexticCommonDyads
open GoldbachSexticGlobalBandPartition
open GoldbachSexticBandOperatorCompletion (TransposedFreeCapacity)
open OAI.CanonicalQuadraticSieve (Supported)
open OAI.DisjointSexticGauss
open GoldbachSexticDivisorAssembly (coprimeOffDiagonal coeffMass)
open UniqueFactorizationMonoid (normalizedFactors)

namespace GoldbachSexticCoprimeBound

theorem coprime_offDiagonal_dyad_bound (W : ℝ → ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hΦ : ∀ t, Φ t = (W t : ℂ)) (hcut : Function.support Φ ⊆ Set.Iic 1)
    {α ε : ℝ} (hα : 7 / 6 ≤ α) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B H : ℝ), 1 ≤ A → 1 ≤ B → 0 ≤ H →
      TransposedFreeCapacity α ε H →
      ∀ (cols : Finset Id), (∀ I ∈ cols, Supported I) →
      (∀ I ∈ cols, ∀ P : Id, (normalizedFactors I).count P < 6) →
      (∀ I ∈ cols, (Ideal.absNorm I : ℝ) ∈ Set.Icc B (2 * B)) →
      ∀ a : Id → ℂ, ‖coprimeOffDiagonal W A cols a‖ ≤ C *
        (A + H * (B ^ (4 * ε) * (A * B) ^ (6 * ε)) *
          (A ^ (1 - α) * B ^ (2 * α - 1) + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ))) * coeffMass cols a := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (α + 2 * ε) (1 / 6 + 2 * ε))
  obtain ⟨Cᵣ, hCᵣ, hRect⟩ := sum_rectangular_band Φ hα hε ((le_max_left ..).trans_lt hN) ((le_max_right ..).trans_lt hN)
  obtain ⟨Cᵤ, hCᵤ, hUnit⟩ := exists_unit_band_weighted_abs_sum_le Φ
  obtain ⟨_, _, hUnitSummable⟩ := exists_unit_band_abs_sum_le Φ
  obtain ⟨Cᵦ, hCᵦ, hBin⟩ := binKeys_card_small_power ε hε
  obtain ⟨C𝓰, hC𝓰, hCommon⟩ := binPair_commonBins_card_small_power ε hε
  let C := max Cᵤ (Cᵣ * C𝓰 * Cᵦ ^ 2)
  refine ⟨C, hCᵤ.trans_le (le_max_left _ _), ?_⟩
  intro A B H hA hB hH hCapacity cols hcols hfree hd a
  have hA₀ := zero_lt_one.trans_le hA
  have hB₀ := zero_lt_one.trans_le hB
  have hsix (I : Id) (hI : I ∈ cols) : SixthPowerFree I :=
    sixthPowerFree_of_factor_counts I (hcols I hI).1 (hfree I hI)
  let mass := coeffMass cols a
  have hmass : 0 ≤ mass := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let p := A ^ (1 - α) * B ^ (2 * α - 1) + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ)
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  let K := Cᵣ * H * mass * (B ^ ε * (A * B) ^ (6 * ε)) * p
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let bins := binKeys B cols
  let common (k l : BinKey) (g : ℕ) := commonDyad (binCols B cols k) (binCols B cols l) g
  let qs (k l : BinKey) := commonBins (binCols B cols k) (binCols B cols l)
  let b (k l : BinKey) (g j : ℕ) := rectangularBand Φ A B cols cols (common k l g) k l a j
  let u (j : ℕ) := if (⊤ : Id) ∈ cols then (a ⊤ * star (a ⊤)) * bandKernel Φ A j ⊤ ⊤ else 0
  let f (j : ℕ) := ∑ p ∈ cols.offDiag.filter (fun p => IsCoprime p.1 p.2),
    (a p.1 * star (a p.2)) * bandKernel Φ A j p.1 p.2
  have hc (k l : BinKey) (g : ℕ) :
      Summable (fun j => ‖b k l g j‖) ∧ ‖∑' j, b k l g j‖ ≤ K := by
    have hbin : ∀ I ∈ binCols B cols k, Supported I := fun I hI => hcols I (Finset.mem_filter.mp hI).1
    have hs (r : Id) (hr : r ∈ common k l g) : Supported r := (commonDyad_window hbin hr).1
    have hcp (r : Id) (hr : r ∈ common k l g) := commonDyad_closed_window hbin hr
    exact hRect (k := k) (l := l) hA hB (commonScale_one_le g) hH hCapacity
      hcols hcols hs hsix hsix hd hd hcp a le_rfl le_rfl
  have hEq (j : ℕ) : f j + u j = ∑ k ∈ bins, ∑ l ∈ bins, ∑ g ∈ qs k l, b k l g j :=
    coprime_offDiag_band_add_unit_eq_sum_masked_rectangles Φ A j B B cols hcols a
  have hUcap : (∑' j, ‖u j‖) ≤ Cᵤ * A * mass := hUnit A hA cols a
  have hUsum : Summable (fun j => ‖u j‖) := by
    by_cases hu : (⊤ : Id) ∈ cols
    · simpa only [u, ite_eq_left hu, norm_mul] using
        ((hUnitSummable A hA).1.mul_left ‖a ⊤ * star (a ⊤)‖)
    · simp only [u, ite_eq_right hu, norm_zero, summable_zero]
  have hBsum : Summable (fun j => ∑ k ∈ bins, ∑ l ∈ bins, ∑ g ∈ qs k l, b k l g j) :=
    summable_sum (s := bins) (fun k _ => summable_sum (s := bins) (fun l _ =>
      summable_sum (s := qs k l) (fun g _ => (hc k l g).1.of_norm)))
  have hTsum :
      (∑' j, ∑ k ∈ bins, ∑ l ∈ bins, ∑ g ∈ qs k l, b k l g j) =
        ∑ k ∈ bins, ∑ l ∈ bins, ∑ g ∈ qs k l, ∑' j, b k l g j := by
    rw [Summable.tsum_finsetSum (fun k _ => summable_sum (s := bins) (fun l _ =>
      summable_sum (s := qs k l) (fun g _ => (hc k l g).1.of_norm)))]
    apply Finset.sum_congr rfl
    intro k _
    rw [Summable.tsum_finsetSum (fun l _ => summable_sum (s := qs k l) (fun g _ => (hc k l g).1.of_norm))]
    apply Finset.sum_congr rfl
    intro l _
    exact Summable.tsum_finsetSum (fun g _ => (hc k l g).1.of_norm)
  have hShift :
      (∑' j, f j) = (∑ k ∈ bins, ∑ l ∈ bins, ∑ g ∈ qs k l, ∑' j, b k l g j) - ∑' j, u j := by
    have he (j : ℕ) : f j = (∑ k ∈ bins, ∑ l ∈ bins, ∑ g ∈ qs k l, b k l g j) - u j :=
      eq_sub_of_add_eq (hEq j)
    rw [tsum_congr he, hBsum.tsum_sub hUsum.of_norm, hTsum]
  have hP : coprimeOffDiagonal W A cols a = ∑' j, f j := by
    simpa only [f, bandKernel, mul_assoc] using
      coprimeOffDiagonal_eq_tsum_crossedDualBands W Φ hΦ hcut A hA₀ cols hcols hfree a
  have hh (k l : BinKey) : ((qs k l).card : ℝ) ≤ C𝓰 * B ^ ε :=
    hCommon B B hB cols cols k l hcols (fun I hI => (hd I hI).2)
  have hb : (bins.card : ℝ) ≤ Cᵦ * B ^ ε := hBin B hB cols hcols hd
  have hSum : ‖∑ k ∈ bins, ∑ l ∈ bins, ∑ g ∈ qs k l, ∑' j, b k l g j‖ ≤
      ((Cᵦ * B ^ ε) ^ 2) * (C𝓰 * B ^ ε) * K := by
    calc
      _ ≤ ∑ k ∈ bins, ∑ l ∈ bins, ∑ g ∈ qs k l, ‖∑' j, b k l g j‖ := by
        apply (norm_sum_le ..).trans
        exact Finset.sum_le_sum (fun k _ => (norm_sum_le ..).trans
          (Finset.sum_le_sum fun l _ => norm_sum_le ..))
      _ ≤ ∑ k ∈ bins, ∑ l ∈ bins, (C𝓰 * B ^ ε) * K := by
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum
        intro l _
        calc
          _ ≤ ∑ _g ∈ qs k l, K := Finset.sum_le_sum fun g _ => (hc k l g).2
          _ = ((qs k l).card : ℝ) * K := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hh k l) hK
      _ = (bins.card : ℝ) ^ 2 * (C𝓰 * B ^ ε) * K := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2) (by positivity)) hK
  rw [hP, hShift]
  apply (norm_sub_le _ _).trans
  apply (add_le_add hSum ((norm_tsum_le_tsum_norm hUsum).trans hUcap)).trans
  change _ ≤ C * (A + H * (B ^ (4 * ε) * (A * B) ^ (6 * ε)) * p) * mass
  let v := (B ^ (4 * ε) * (A * B) ^ (6 * ε)) * p
  have hv : 0 ≤ v := by dsimp only [v]; positivity
  calc
    _ = ((Cᵣ * C𝓰 * Cᵦ ^ 2) * (H * v) + Cᵤ * A) * mass := by
      have he : B ^ (4 * ε) = B ^ ε * B ^ ε * B ^ ε * B ^ ε := by
        rw [show 4 * ε = ε + ε + ε + ε by ring, Real.rpow_add hB₀, Real.rpow_add hB₀, Real.rpow_add hB₀]
      dsimp only [K, v]
      rw [he]
      ring
    _ ≤ (C * (H * v) + C * A) * mass :=
      mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hH hv))
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hA₀.le)) hmass
    _ = _ := by dsimp only [v]; ring

theorem coprime_offDiagonal_dyad_pow_bound (W : ℝ → ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hΦ : ∀ t, Φ t = (W t : ℂ)) (hcut : Function.support Φ ⊆ Set.Iic 1)
    {α ε : ℝ} (hα : 7 / 6 ≤ α) (hε : 0 < ε) {H : ℝ} (hH : 0 ≤ H)
    (hCapacity : TransposedFreeCapacity α ε H) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      ∀ (cols : Finset Id), (∀ I ∈ cols, Supported I) →
      (∀ I ∈ cols, ∀ P : Id, (normalizedFactors I).count P < 6) →
      (∀ I ∈ cols, (Ideal.absNorm I : ℝ) ∈ Set.Icc B (2 * B)) →
      ∀ a : Id → ℂ, ‖coprimeOffDiagonal W A cols a‖ ≤ C * (A * B) ^ (10 * ε) *
        (A + A ^ (1 - α) * B ^ (2 * α - 1) + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ)) * coeffMass cols a := by
  obtain ⟨C, hC, hb⟩ := coprime_offDiagonal_dyad_bound W Φ hΦ hcut hα hε
  let H₁ := max 1 H
  have hH₁ : 1 ≤ H₁ := le_max_left _ _
  have hH' : H ≤ H₁ := le_max_right _ _
  refine ⟨C * H₁, mul_pos hC (zero_lt_one.trans_le hH₁), ?_⟩
  intro A B hA hB cols hcols hfree hd a
  have hA₀ := zero_lt_one.trans_le hA
  have hB₀ := zero_lt_one.trans_le hB
  have hmass : 0 ≤ coeffMass cols a := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let p := A ^ (1 - α) * B ^ (2 * α - 1) + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ)
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  let loss := (A * B) ^ (10 * ε)
  have hone : 1 ≤ loss := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hA hB) (by positivity)
  have hloss : B ^ (4 * ε) * (A * B) ^ (6 * ε) ≤ loss := by
    calc
      _ ≤ (A * B) ^ (4 * ε) * (A * B) ^ (6 * ε) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hB₀.le
          (le_mul_of_one_le_left hB₀.le hA) (by positivity)) (by positivity)
      _ = _ := by
        dsimp only [loss]
        rw [← Real.rpow_add (mul_pos hA₀ hB₀), show 4 * ε + 6 * ε = 10 * ε by ring]
  apply (hb A B H hA hB hH hCapacity cols hcols hfree hd a).trans
  have hfirst : A ≤ H₁ * loss * A :=
    le_mul_of_one_le_left hA₀.le (one_le_mul_of_one_le_of_one_le hH₁ hone)
  have hsecond : H * (B ^ (4 * ε) * (A * B) ^ (6 * ε)) * p ≤ H₁ * loss * p :=
    mul_le_mul_of_nonneg_right (mul_le_mul hH' hloss (by positivity)
      (zero_le_one.trans hH₁)) hp
  calc
    _ ≤ C * (H₁ * loss * A + H₁ * loss * p) * coeffMass cols a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hC.le) hmass
    _ = _ := by dsimp only [loss, p]; ring

end GoldbachSexticCoprimeBound

#print axioms GoldbachSexticCoprimeBound.coprime_offDiagonal_dyad_bound
#print axioms GoldbachSexticCoprimeBound.coprime_offDiagonal_dyad_pow_bound
