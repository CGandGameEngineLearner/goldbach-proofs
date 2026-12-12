import GbSexticBandKernel

open scoped BigOperators Classical
open OAI.ActualEisensteinCubic (O)
open OAI.CanonicalQuadraticSieve (Supported)
open OAI.IdealMobiusDivisorSum (idealDivisors mem_idealDivisors)
open GoldbachSexticRadicalReindex
open GoldbachSexticPhaseBins (BinKey binCols)
open GoldbachSexticHandleRectangle (sharedDivisor_supported_squarefree)

namespace GoldbachSexticCommonDyads

noncomputable section
local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

def commonNormBin (r : Id) : ℕ := (Ideal.absNorm r).log2

def commonScale (j : ℕ) : ℝ := (2 : ℝ) ^ j

theorem commonScale_one_le (j : ℕ) : 1 ≤ commonScale j := by
  rw [commonScale]
  exact one_le_pow₀ (by norm_num)

def commonBins (left right : Finset Id) : Finset ℕ :=
  (sharedRadicalDivisors left right).image commonNormBin

def commonDyad (left right : Finset Id) (j : ℕ) : Finset Id :=
  (sharedRadicalDivisors left right).filter (fun r => commonNormBin r = j)

theorem sum_commonDyads {M : Type*} [AddCommMonoid M] (left right : Finset Id) (f : Id → M) :
    (∑ r ∈ sharedRadicalDivisors left right, f r) =
      ∑ j ∈ commonBins left right, ∑ r ∈ commonDyad left right j, f r :=
  (Finset.sum_fiberwise_of_maps_to (fun _ hr => Finset.mem_image_of_mem commonNormBin hr) f).symm

theorem commonDyad_window {left right : Finset Id} (hleft : ∀ A ∈ left, Supported A)
    {r : Id} {j : ℕ} (hr : r ∈ commonDyad left right j) :
    Supported r ∧ Squarefree r ∧ N[r] ∈ Set.Ico (commonScale j) (2 * commonScale j) := by
  obtain ⟨hs, hj⟩ := Finset.mem_filter.mp hr
  obtain ⟨hsr, hsq⟩ := sharedDivisor_supported_squarefree hleft hs
  have hn : Ideal.absNorm r ≠ 0 := fun h => hsr.1 (Ideal.absNorm_eq_zero_iff.mp h)
  refine ⟨hsr, hsq, ?_⟩
  change (Ideal.absNorm r).log2 = j at hj
  have hl := Nat.log2_self_le hn
  have hu := Nat.lt_log2_self (n := Ideal.absNorm r)
  rw [hj] at hl hu
  refine ⟨?_, ?_⟩
  · rw [commonScale]
    exact_mod_cast hl
  · rw [commonScale, ← pow_succ']
    exact_mod_cast hu

theorem commonDyad_closed_window {left right : Finset Id} (hleft : ∀ A ∈ left, Supported A)
    {r : Id} {j : ℕ} (hr : r ∈ commonDyad left right j) :
    N[r] ∈ Set.Icc (commonScale j) (2 * commonScale j) := by
  obtain ⟨_, _, hl, hu⟩ := commonDyad_window hleft hr
  exact ⟨hl, hu.le⟩

theorem common_dvd_of_handle {cols : Finset Id} {r : Id} {h : RadicalHandle}
    (hcols : ∀ A ∈ cols, Supported A) (hh : h ∈ handleCols cols r) :
    r ∣ (restore h).radical ∧ r ∣ restore h := by
  obtain ⟨_, hr, _, hrad⟩ := handleCols_spec hcols hh
  have hd : r ∣ (restore h).radical := by
    rw [hrad, handleRadical, hr]
    exact dvd_mul_right _ _
  exact ⟨hd, hd.trans (Ideal.dvd_iff_le.mpr Ideal.le_radical)⟩

theorem common_absNorm_le {left right : Finset Id} {r : Id} {B : ℝ}
    (hleft : ∀ A ∈ left, Supported A) (hB : ∀ A ∈ left, N[A] ≤ 2 * B)
    (hr : r ∈ sharedRadicalDivisors left right) : N[r] ≤ 2 * B := by
  obtain ⟨P, U, hh⟩ := GoldbachSexticHandleRectangle.exists_handle_of_mem_divisorPool
    hleft (Finset.mem_inter.mp hr).1
  have hm := (handleCols_spec hleft hh).1
  have hpos : 0 < Ideal.absNorm (restore (P, r, U)) := Nat.pos_of_ne_zero
    (fun h => (hleft _ hm).1 (Ideal.absNorm_eq_zero_iff.mp h))
  have hN := Nat.le_of_dvd hpos (map_dvd Ideal.absNorm (common_dvd_of_handle hleft hh).2)
  exact (Nat.cast_le.mpr hN).trans (hB _ hm)

theorem commonBins_card_le_log {left right : Finset Id} {B : ℝ} (hB : 1 ≤ B)
    (hleft : ∀ A ∈ left, Supported A) (hcap : ∀ A ∈ left, N[A] ≤ 2 * B) :
    (commonBins left right).card ≤ (⌊2 * B⌋₊).log2 + 1 := by
  have hB2 : 0 ≤ 2 * B := by linarith
  let n := ⌊2 * B⌋₊
  have hn : 1 ≤ n := (Nat.le_floor_iff hB2).mpr (by norm_num; linarith)
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_one.trans_le hn)
  have hsub : commonBins left right ⊆ Finset.range (n.log2 + 1) := by
    intro j hj
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
    apply Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    apply (Nat.le_log2 hn0).mpr
    have h0 := (sharedDivisor_supported_squarefree hleft hr).1.1
    have hnr : Ideal.absNorm r ≠ 0 := fun h => h0 (Ideal.absNorm_eq_zero_iff.mp h)
    exact (Nat.log2_self_le hnr).trans (Nat.le_floor (common_absNorm_le hleft hcap hr))
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)

theorem commonBins_card_small_power (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ), 1 ≤ B → ∀ left right : Finset Id,
      (∀ A ∈ left, Supported A) → (∀ A ∈ left, N[A] ≤ 2 * B) →
      ((commonBins left right).card : ℝ) ≤ C * B ^ ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c := ((2 : ℝ) ^ ε) / (ε * Real.log 2)
  refine ⟨c + 1, by dsimp [c]; positivity, fun B hB left right hleft hcap => ?_⟩
  let n := ⌊2 * B⌋₊
  have hB2 : 0 ≤ 2 * B := by linarith
  have hn : 1 ≤ n := (Nat.le_floor_iff hB2).mpr (by norm_num; linarith)
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_one.trans_le hn
  have hlog : (n.log2 : ℝ) ≤ Real.logb 2 (2 * B) :=
    (Real.log2_le_logb n).trans (Real.logb_le_logb_of_le (by norm_num) hnpos (Nat.floor_le hB2))
  have hlogp : Real.logb 2 (2 * B) ≤ c * B ^ ε := by
    calc
      _ ≤ ((2 * B) ^ ε / ε) / Real.log 2 :=
        div_le_div_of_nonneg_right (Real.log_le_rpow_div hB2 hε) hlog2.le
      _ = _ := by rw [Real.mul_rpow (by norm_num) (zero_le_one.trans hB), div_div]; dsimp [c]; ring
  calc
    _ ≤ (n.log2 : ℝ) + 1 := by exact_mod_cast commonBins_card_le_log hB hleft hcap
    _ ≤ c * B ^ ε + B ^ ε := add_le_add (hlog.trans hlogp) (Real.one_le_rpow hB hε.le)
    _ = _ := by ring

theorem binPair_commonBins_card_small_power (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B₁ B₂ : ℝ), 1 ≤ B₁ → ∀ (left right : Finset Id) (k l : BinKey),
      (∀ A ∈ left, Supported A) → (∀ A ∈ left, N[A] ≤ 2 * B₁) →
      ((commonBins (binCols B₁ left k) (binCols B₂ right l)).card : ℝ) ≤ C * B₁ ^ ε := by
  obtain ⟨C, hC, hcount⟩ := commonBins_card_small_power ε hε
  refine ⟨C, hC, fun B₁ B₂ hB left right k l hs hc => ?_⟩
  exact hcount B₁ hB _ _ (fun A hA => hs A (Finset.mem_filter.mp hA).1)
    (fun A hA => hc A (Finset.mem_filter.mp hA).1)

theorem active_common_card_small_power (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (A : Id) (common : Finset Id),
      A ≠ 0 → N[A] ≤ 2 * B →
      ((common.filter (fun r => r ∣ A.radical)).card : ℝ) ≤ C * B ^ ε := by
  obtain ⟨C, hC, hcount⟩ := OAI.IdealDivisorBound.ideal_divisor_small_power ε hε
  refine ⟨C * (2 : ℝ) ^ ε, by positivity, fun B A common hA hB => ?_⟩
  have hsub : common.filter (fun r => r ∣ A.radical) ⊆ idealDivisors A := by
    intro r hr
    exact (mem_idealDivisors hA).mpr ((Finset.mem_filter.mp hr).2.trans
      (Ideal.dvd_iff_le.mpr Ideal.le_radical))
  have hB0 : 0 ≤ B := by linarith [Nat.cast_nonneg (α := ℝ) (Ideal.absNorm A)]
  calc
    _ ≤ ((idealDivisors A).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ C * N[A] ^ ε := hcount A hA
    _ ≤ C * (2 * B) ^ ε := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hB hε.le) hC.le
    _ = _ := by rw [Real.mul_rpow (by norm_num) hB0, mul_assoc]

theorem handle_common_coeff_mass_small_power (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (cols common : Finset Id) (a : Id → ℂ),
      (∀ A ∈ cols, Supported A) → (∀ A ∈ cols, N[A] ≤ 2 * B) →
      (∑ r ∈ common, ∑ h ∈ handleCols cols r, ‖a (restore h)‖ ^ 2) ≤
        C * B ^ ε * ∑ A ∈ cols, ‖a A‖ ^ 2 := by
  obtain ⟨C, hC, hcount⟩ := active_common_card_small_power ε hε
  refine ⟨C, hC, fun B cols common a hs hB => ?_⟩
  simp_rw [handleCols_coeff_mass cols hs, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro A hA
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hcount B A common (hs A hA).1 (hB A hA)) (sq_nonneg _)

end
end GoldbachSexticCommonDyads

#print axioms GoldbachSexticCommonDyads.sum_commonDyads
#print axioms GoldbachSexticCommonDyads.commonDyad_window
#print axioms GoldbachSexticCommonDyads.binPair_commonBins_card_small_power
#print axioms GoldbachSexticCommonDyads.handle_common_coeff_mass_small_power
