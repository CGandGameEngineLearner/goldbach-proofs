import Mathlib

/- SPDX-License-Identifier: Apache-2.0
Based on NF01 by rainbowxxx, CGandGameEngineLearner/goldbach-proofs.
Modified for NZ01. The even exponent construction balances every residue. -/

noncomputable section
namespace Nz01Proof
open Finset Filter MeasureTheory Set
open scoped Classical

lemma eventually_pow_two_log_rpow {A r : ℝ} (hr : 0 < r) :
    ∀ᶠ k : ℕ in atTop, A * Real.log ((2 ^ k : ℕ) : ℝ) ^ (12 : ℕ) ≤ ((2 ^ k : ℕ) : ℝ) ^ r := by
  have h1 : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (r / 12)) :=
    isLittleO_log_rpow_atTop (by positivity)
  have htend : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
    have h2 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2
  have h2 : ∀ᶠ x : ℝ in atTop,
      |Real.log x| ≤ (1 / (max |A| 1 + 1)) ^ (1 / 12 : ℝ) * |x ^ (r / 12)| := by
    have hc : 0 < (1 / (max |A| 1 + 1)) ^ (1 / 12 : ℝ) := by positivity
    exact (h1.bound hc).mono fun x hx => by simpa [Real.norm_eq_abs] using hx
  filter_upwards [htend.eventually h2, htend.eventually_ge_atTop 2] with k hk hx2
  set X : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hXpos : 0 < X := by linarith
  have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  rw [abs_of_nonneg hlog_nn, abs_of_nonneg (Real.rpow_nonneg hXpos.le _)] at hk
  have hpow12 : Real.log X ^ (12 : ℕ) ≤ (1 / (max |A| 1 + 1)) * X ^ r := by
    have h12 := pow_le_pow_left₀ hlog_nn hk 12
    rw [mul_pow] at h12
    have hc12 : ((1 / (max |A| 1 + 1)) ^ (1 / 12 : ℝ)) ^ (12 : ℕ) = 1 / (max |A| 1 + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hX12 : (X ^ (r / 12)) ^ (12 : ℕ) = X ^ r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      ring_nf
    rw [hc12, hX12] at h12
    exact h12
  have hA_le : A ≤ max |A| 1 + 1 := by
    have := le_abs_self A
    have := le_max_left |A| 1
    linarith
  have hposA : 0 < max |A| 1 + 1 := by linarith [le_max_right |A| 1]
  calc A * Real.log X ^ (12 : ℕ)
      ≤ (max |A| 1 + 1) * Real.log X ^ (12 : ℕ) := mul_le_mul_of_nonneg_right hA_le (pow_nonneg hlog_nn 12)
    _ ≤ (max |A| 1 + 1) * ((1 / (max |A| 1 + 1)) * X ^ r) := mul_le_mul_of_nonneg_left hpow12 hposA.le
    _ = X ^ r := by field_simp [hposA.ne']

lemma eventually_exp_sqrt_dominates {A c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop,
      A * Real.log ((2 ^ k : ℕ) : ℝ) ^ (8 : ℕ) *
        Real.exp (-c * Real.sqrt (Real.log ((2 ^ k : ℕ) : ℝ))) ≤ 1 := by
  have htendX : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have htendU : Tendsto (fun k : ℕ => c * Real.sqrt (Real.log ((2 ^ k : ℕ) : ℝ))) atTop atTop :=
    (Tendsto.const_mul_atTop hc (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).comp htendX
  have htend0 : Tendsto (fun y : ℝ => y ^ (16 : ℕ) * Real.exp (-y)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 16
  have hposA : 0 < max |A| 1 + 1 := by linarith [le_max_right |A| 1]
  have hε : 0 < c ^ (16 : ℕ) / (max |A| 1 + 1) := by positivity
  have hbound : ∀ᶠ y : ℝ in atTop, y ^ (16 : ℕ) * Real.exp (-y) < c ^ (16 : ℕ) / (max |A| 1 + 1) :=
    htend0.eventually (gt_mem_nhds hε)
  filter_upwards [htendU.eventually hbound, htendX.eventually_ge_atTop 2] with k hk hx2
  set L := Real.log ((2 ^ k : ℕ) : ℝ)
  set u := Real.sqrt L
  have hLnn : 0 ≤ L := Real.log_nonneg (by linarith)
  have hu16 : u ^ (16 : ℕ) = L ^ (8 : ℕ) := by
    have hsq : u ^ (2 : ℕ) = L := Real.sq_sqrt hLnn
    rw [show (16 : ℕ) = 2 * 8 by rfl, pow_mul, hsq]
  have hmul : (c * u) ^ (16 : ℕ) * Real.exp (-(c * u)) =
      c ^ (16 : ℕ) * (L ^ (8 : ℕ) * Real.exp (-c * u)) := by
    rw [mul_pow, hu16, neg_mul]; ring
  rw [hmul] at hk
  have hc16 : 0 < c ^ (16 : ℕ) := pow_pos hc 16
  have hL8 : L ^ (8 : ℕ) * Real.exp (-c * u) ≤ 1 / (max |A| 1 + 1) := by
    have h1 : c ^ (16 : ℕ) * (L ^ (8 : ℕ) * Real.exp (-c * u)) ≤ c ^ (16 : ℕ) * (1 / (max |A| 1 + 1)) := by
      rw [mul_one_div]; exact hk.le
    exact le_of_mul_le_mul_left h1 hc16
  have hA_le : A ≤ max |A| 1 + 1 := by linarith [le_abs_self A, le_max_left |A| 1]
  calc A * L ^ (8 : ℕ) * Real.exp (-c * u)
      = A * (L ^ (8 : ℕ) * Real.exp (-c * u)) := by ring
    _ ≤ (max |A| 1 + 1) * (L ^ (8 : ℕ) * Real.exp (-c * u)) :=
        mul_le_mul_of_nonneg_right hA_le (by positivity)
    _ ≤ (max |A| 1 + 1) * (1 / (max |A| 1 + 1)) := mul_le_mul_of_nonneg_left hL8 hposA.le
    _ = 1 := by field_simp [hposA.ne']

lemma eventually_log_log_cube_le_log :
    ∀ᶠ k : ℕ in atTop,
      80 * Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) ^ (3 : ℕ) ≤ Real.log ((2 ^ k : ℕ) : ℝ) := by
  have htendL : Tendsto (fun k : ℕ => Real.log ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have ho : (fun y : ℝ => Real.log y) =o[atTop] (fun y : ℝ => y ^ (1 / 3 : ℝ)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have hbound : ∀ᶠ y : ℝ in atTop,
      |Real.log y| ≤ (1 / 5 : ℝ) * |y ^ (1 / 3 : ℝ)| :=
    (ho.bound (by norm_num : (0 : ℝ) < 1 / 5)).mono fun y hy => by
      simpa [Real.norm_eq_abs] using hy
  filter_upwards [htendL.eventually hbound, htendL.eventually_ge_atTop 2] with k hk hL2
  set L := Real.log ((2 ^ k : ℕ) : ℝ)
  have hLpos : 0 < L := by linarith
  have hll_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  rw [abs_of_nonneg hll_nn, abs_of_nonneg (Real.rpow_nonneg hLpos.le _)] at hk
  have h3 := pow_le_pow_left₀ hll_nn hk 3
  have hL3 : (L ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    norm_num
  rw [mul_pow, hL3] at h3
  norm_num at h3
  linarith

lemma eventually_log_log_fourth_le_log :
    ∀ᶠ k : ℕ in atTop,
      80 * Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) ^ (4 : ℕ) ≤ Real.log ((2 ^ k : ℕ) : ℝ) := by
  have htendL : Tendsto (fun k : ℕ => Real.log ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have ho : (fun y : ℝ => Real.log y) =o[atTop] (fun y : ℝ => y ^ (1 / 4 : ℝ)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have hbound : ∀ᶠ y : ℝ in atTop,
      |Real.log y| ≤ (1 / 5 : ℝ) * |y ^ (1 / 4 : ℝ)| :=
    (ho.bound (by norm_num : (0 : ℝ) < 1 / 5)).mono fun y hy => by
      simpa [Real.norm_eq_abs] using hy
  filter_upwards [htendL.eventually hbound, htendL.eventually_ge_atTop 2] with k hk hL2
  set L := Real.log ((2 ^ k : ℕ) : ℝ)
  have hLpos : 0 < L := by linarith
  have hll_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  rw [abs_of_nonneg hll_nn, abs_of_nonneg (Real.rpow_nonneg hLpos.le _)] at hk
  have h3 := pow_le_pow_left₀ hll_nn hk 4
  have hL3 : (L ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    norm_num
  rw [mul_pow, hL3] at h3
  norm_num at h3
  linarith


lemma keep_and_score_of_decomp
    {n m : ℕ} {S S_P S_1 S_2 : Finset ℕ} {α₁ β₁ α₂ β₂ : ℝ}
    (hn : 4 ≤ n)
    (h13 : 1 / 3 < α₁) (h1 : α₁ < β₁) (h12 : β₁ < α₂) (h2 : α₂ < β₂) (_h2_half : β₂ < 1 / 2)
    (hkeep : S.filter (fun q => ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p ^ 3 ≤ n → ¬ p ∣ (n - q)) =
      S_P ∪ S_1 ∪ S_2)
    (hdP1 : Disjoint S_P S_1) (hdP2 : Disjoint S_P S_2) (hd12 : Disjoint S_1 S_2)
    (hcP : S_P.card = 2 * m) (hc1 : S_1.card = m) (hc2 : S_2.card = 2 * m)
    (hP : ∀ q ∈ S_P, Nat.Prime (n - q) ∧ (1 / 2 : ℝ) * Real.log n < Real.log ((n - q : ℕ) : ℝ))
    (hS1 : ∀ q ∈ S_1, ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ n - q = p₁ * p₂ ∧
      α₁ * Real.log n < Real.log p₁ ∧ Real.log p₁ ≤ β₁ * Real.log n ∧
      (1 / 2 : ℝ) * Real.log n < Real.log p₂)
    (hS2 : ∀ q ∈ S_2, ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ n - q = p₁ * p₂ ∧
      α₂ * Real.log n < Real.log p₁ ∧ Real.log p₁ ≤ β₂ * Real.log n ∧
      (1 / 2 : ℝ) * Real.log n < Real.log p₂) :
    let rough := fun n x : ℕ => ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p ^ 3 ≤ n → ¬ p ∣ x
    let keep := fun (n : ℕ) (S : Finset ℕ) => S.filter fun q => rough n (n - q)
    let r := fun n S => ((keep n S).card : ℝ)
    let d := fun (n : ℕ) (S : Finset ℕ) =>
      (((keep n S).filter fun q => ¬ Nat.Prime (n - q)).card : ℝ)
    let score := fun (n : ℕ) (S : Finset ℕ) (s : ℝ) =>
      let a := (((keep n S).filter fun q => ∃ p ∈ Finset.Icc 2 n,
        Nat.Prime p ∧ n < p ^ 3 ∧ Real.log p ≤ s * Real.log n ∧ p ∣ n - q).card : ℝ)
      min (r n S - 4 * a) (r n S + 30 * a - 10 * d n S)
    r n S = 5 * (m : ℝ) ∧
    d n S = 3 * (m : ℝ) ∧
    (∀ s ∈ Set.Icc (1 / 3 : ℝ) (1 / 2), s ≤ α₁ → score n S s ≤ -(25 * (m : ℝ))) ∧
    (∀ s ∈ Set.Icc (1 / 3 : ℝ) (1 / 2), β₁ ≤ s → s ≤ α₂ → score n S s = (m : ℝ)) ∧
    (∀ s ∈ Set.Icc (1 / 3 : ℝ) (1 / 2), β₂ ≤ s → score n S s ≤ -(7 * (m : ℝ))) := by
  intro rough keep r d score
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hr_eq : r n S = 5 * (m : ℝ) := by
    dsimp only [r, keep, rough]
    rw [hkeep, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdP2, hd12⟩),
      Finset.card_union_of_disjoint hdP1, hcP, hc1, hc2]
    push_cast; ring
  have hd_eq : d n S = 3 * (m : ℝ) := by
    dsimp only [d, keep, rough]
    rw [hkeep]
    have hfilt : (S_P ∪ S_1 ∪ S_2).filter (fun q => ¬ Nat.Prime (n - q)) = S_1 ∪ S_2 := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨(hqP | hq1) | hq2, hnp⟩
        · exact absurd (hP q hqP).1 hnp
        · exact Or.inl hq1
        · exact Or.inr hq2
      · rintro (hq1 | hq2)
        · rcases hS1 q hq1 with ⟨p₁, p₂, hp1, hp2, hprod, _⟩
          refine ⟨Or.inl (Or.inr hq1), ?_⟩
          rw [hprod]
          exact Nat.not_prime_mul hp1.ne_one hp2.ne_one
        · rcases hS2 q hq2 with ⟨p₁, p₂, hp1, hp2, hprod, _⟩
          refine ⟨Or.inr hq2, ?_⟩
          rw [hprod]
          exact Nat.not_prime_mul hp1.ne_one hp2.ne_one
    rw [hfilt, Finset.card_union_of_disjoint hd12, hc1, hc2]
    push_cast; ring
  have hpred_P : ∀ s ∈ Set.Icc (1 / 3 : ℝ) (1 / 2), ∀ q ∈ S_P,
      ¬ (∃ p ∈ Finset.Icc 2 n, Nat.Prime p ∧ n < p ^ 3 ∧ Real.log p ≤ s * Real.log n ∧ p ∣ n - q) := by
    intro s hs q hq
    rintro ⟨p, _, hp_pr, _, hlogp, hdvd⟩
    have hqP := hP q hq
    have hpeq : p = n - q := (Nat.prime_dvd_prime_iff_eq hp_pr hqP.1).mp hdvd
    subst hpeq
    have hs_le : s * Real.log n ≤ (1 / 2 : ℝ) * Real.log n :=
      mul_le_mul_of_nonneg_right hs.2 hlogn_pos.le
    linarith [hqP.2]
  have hpred_sp_iff : ∀ s ∈ Set.Icc (1 / 3 : ℝ) (1 / 2), ∀ q p₁ p₂ : ℕ,
      p₁.Prime → p₂.Prime → n - q = p₁ * p₂ →
      (1 / 3 : ℝ) * Real.log n < Real.log p₁ →
      (1 / 2 : ℝ) * Real.log n < Real.log p₂ →
      ((∃ p ∈ Finset.Icc 2 n, Nat.Prime p ∧ n < p ^ 3 ∧ Real.log p ≤ s * Real.log n ∧ p ∣ n - q) ↔
        Real.log p₁ ≤ s * Real.log n) := by
    intro s hs q p₁ p₂ hp1 hp2 hprod hlog1 hlog2
    constructor
    · rintro ⟨p, _, hp_pr, _, hlogp, hdvd⟩
      rw [hprod] at hdvd
      rcases hp_pr.dvd_mul.mp hdvd with hd1 | hd2
      · rw [(Nat.prime_dvd_prime_iff_eq hp_pr hp1).mp hd1] at hlogp
        exact hlogp
      · rw [(Nat.prime_dvd_prime_iff_eq hp_pr hp2).mp hd2] at hlogp
        have hs_le : s * Real.log n ≤ (1 / 2 : ℝ) * Real.log n :=
          mul_le_mul_of_nonneg_right hs.2 hlogn_pos.le
        linarith
    · intro hle
      have hp1_le_n : p₁ ≤ n := by
        have : p₁ ≤ p₁ * p₂ := Nat.le_mul_of_pos_right p₁ hp2.pos
        omega
      have hn_lt_cube : n < p₁ ^ 3 := by
        have h3 : Real.log n < Real.log ((p₁ ^ 3 : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith
        exact_mod_cast (Real.log_lt_log_iff hn_pos (by exact_mod_cast pow_pos hp1.pos 3)).mp h3
      exact ⟨p₁, Finset.mem_Icc.mpr ⟨hp1.two_le, hp1_le_n⟩, hp1, hn_lt_cube, hle,
        hprod ▸ dvd_mul_right p₁ p₂⟩
  refine ⟨hr_eq, hd_eq, ?_, ?_, ?_⟩
  · intro s hs hsa
    dsimp only [score]
    have ha0 : (((keep n S).filter fun q => ∃ p ∈ Finset.Icc 2 n,
        Nat.Prime p ∧ n < p ^ 3 ∧ Real.log p ≤ s * Real.log n ∧ p ∣ n - q).card : ℝ) = 0 := by
      suffices ((keep n S).filter fun q => ∃ p ∈ Finset.Icc 2 n,
          Nat.Prime p ∧ n < p ^ 3 ∧ Real.log p ≤ s * Real.log n ∧ p ∣ n - q) = ∅ by
        rw [this, Finset.card_empty, Nat.cast_zero]
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      rw [Finset.mem_filter] at hq
      dsimp only [keep, rough] at hq
      rw [hkeep] at hq
      rcases Finset.mem_union.mp hq.1 with hqP1 | hq2
      · rcases Finset.mem_union.mp hqP1 with hqP | hq1
        · exact hpred_P s hs q hqP hq.2
        · rcases hS1 q hq1 with ⟨p₁, p₂, hp1, hp2, hprod, hl1, _, hl2⟩
          have hiff := (hpred_sp_iff s hs q p₁ p₂ hp1 hp2 hprod (by nlinarith) hl2).mp hq.2
          have : s * Real.log n ≤ α₁ * Real.log n := mul_le_mul_of_nonneg_right hsa hlogn_pos.le
          linarith
      · rcases hS2 q hq2 with ⟨p₁, p₂, hp1, hp2, hprod, hl1, _, hl2⟩
        have hiff := (hpred_sp_iff s hs q p₁ p₂ hp1 hp2 hprod (by nlinarith) hl2).mp hq.2
        have : s * Real.log n ≤ α₂ * Real.log n := mul_le_mul_of_nonneg_right (by linarith) hlogn_pos.le
        linarith
    rw [ha0, hr_eq, hd_eq]
    exact min_le_of_right_le (by linarith)
  · intro s hs hsb hsa
    dsimp only [score]
    have ha1 : (((keep n S).filter fun q => ∃ p ∈ Finset.Icc 2 n,
        Nat.Prime p ∧ n < p ^ 3 ∧ Real.log p ≤ s * Real.log n ∧ p ∣ n - q).card : ℝ) = (m : ℝ) := by
      suffices ((keep n S).filter fun q => ∃ p ∈ Finset.Icc 2 n,
          Nat.Prime p ∧ n < p ^ 3 ∧ Real.log p ≤ s * Real.log n ∧ p ∣ n - q) = S_1 by
        rw [this, hc1]
      ext q
      simp only [Finset.mem_filter, keep, rough, hkeep, Finset.mem_union]
      constructor
      · rintro ⟨(hqP | hq1) | hq2, hpred⟩
        · exact absurd hpred (hpred_P s hs q hqP)
        · exact hq1
        · rcases hS2 q hq2 with ⟨p₁, p₂, hp1, hp2, hprod, hl1, _, hl2⟩
          have hiff := (hpred_sp_iff s hs q p₁ p₂ hp1 hp2 hprod (by nlinarith) hl2).mp hpred
          have : s * Real.log n ≤ α₂ * Real.log n := mul_le_mul_of_nonneg_right hsa hlogn_pos.le
          linarith
      · intro hq1
        rcases hS1 q hq1 with ⟨p₁, p₂, hp1, hp2, hprod, hl1, hl1u, hl2⟩
        refine ⟨Or.inl (Or.inr hq1), (hpred_sp_iff s hs q p₁ p₂ hp1 hp2 hprod (by nlinarith) hl2).mpr ?_⟩
        exact hl1u.trans (mul_le_mul_of_nonneg_right hsb hlogn_pos.le)
    rw [ha1, hr_eq, hd_eq]
    have : 5 * (m : ℝ) - 4 * (m : ℝ) = (m : ℝ) := by ring
    have h2m : 5 * (m : ℝ) + 30 * (m : ℝ) - 10 * (3 * (m : ℝ)) = 5 * (m : ℝ) := by ring
    rw [this, h2m, min_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) m])]
  · intro s hs hsb
    dsimp only [score]
    have ha3 : (((keep n S).filter fun q => ∃ p ∈ Finset.Icc 2 n,
        Nat.Prime p ∧ n < p ^ 3 ∧ Real.log p ≤ s * Real.log n ∧ p ∣ n - q).card : ℝ) = 3 * (m : ℝ) := by
      suffices ((keep n S).filter fun q => ∃ p ∈ Finset.Icc 2 n,
          Nat.Prime p ∧ n < p ^ 3 ∧ Real.log p ≤ s * Real.log n ∧ p ∣ n - q) = S_1 ∪ S_2 by
        rw [this, Finset.card_union_of_disjoint hd12, hc1, hc2]; push_cast; ring
      ext q
      simp only [Finset.mem_filter, keep, rough, hkeep, Finset.mem_union]
      constructor
      · rintro ⟨(hqP | hq1) | hq2, hpred⟩
        · exact absurd hpred (hpred_P s hs q hqP)
        · exact Or.inl hq1
        · exact Or.inr hq2
      · rintro (hq1 | hq2)
        · rcases hS1 q hq1 with ⟨p₁, p₂, hp1, hp2, hprod, hl1, hl1u, hl2⟩
          refine ⟨Or.inl (Or.inr hq1), (hpred_sp_iff s hs q p₁ p₂ hp1 hp2 hprod (by nlinarith) hl2).mpr ?_⟩
          exact hl1u.trans (mul_le_mul_of_nonneg_right (by linarith) hlogn_pos.le)
        · rcases hS2 q hq2 with ⟨p₁, p₂, hp1, hp2, hprod, hl1, hl1u, hl2⟩
          refine ⟨Or.inr hq2, (hpred_sp_iff s hs q p₁ p₂ hp1 hp2 hprod (by nlinarith) hl2).mpr ?_⟩
          exact hl1u.trans (mul_le_mul_of_nonneg_right hsb hlogn_pos.le)
    rw [ha3, hr_eq, hd_eq]
    exact min_le_of_left_le (by linarith)

end Nz01Proof
