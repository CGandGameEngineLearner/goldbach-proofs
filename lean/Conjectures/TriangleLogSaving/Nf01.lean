import Mathlib
import Conjectures.TriangleLogSaving.Nf01.Aux1
import Conjectures.TriangleLogSaving.Nf01.Aux2

noncomputable section

namespace Nf01Proof

open Finset Filter MeasureTheory Set
open scoped Classical

/-! ### Section 6: Asymptotic threshold for sufficiently large `k` -/

private lemma eventually_pow_two_log_rpow {A r : ℝ} (hr : 0 < r) :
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

private lemma eventually_exp_sqrt_dominates {A c : ℝ} (hc : 0 < c) :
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

private lemma eventually_log_log_cube_le_log :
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

/-! ### Section 7: Score decomposition helper and main theorem `Conjectures.TriangleLogSaving.Nf01` -/

private lemma keep_and_score_of_decomp
    {n m : ℕ} {S S_P S_1 S_2 : Finset ℕ} {α₁ β₁ α₂ β₂ : ℝ}
    (hn : 4 ≤ n)
    (h13 : 1 / 3 < α₁) (h1 : α₁ < β₁) (h12 : β₁ < α₂) (h2 : α₂ < β₂) (h2_half : β₂ < 1 / 2)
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

set_option maxHeartbeats 4000000 in
private lemma main_nf01 :
    open scoped Classical in
    let win := fun n : ℕ => (Finset.range n).filter fun q => n < 2 * q ∧ 4 * q ≤ 3 * n
    let rough := fun n x : ℕ =>
      ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p ^ 3 ≤ n → ¬ p ∣ x
    let scale := fun n : ℕ => (n : ℝ) / (Real.log n) ^ 2
    let keep := fun (n : ℕ) (S : Finset ℕ) => S.filter fun q => rough n (n - q)
    let r := fun n S => ((keep n S).card : ℝ)
    let d := fun (n : ℕ) (S : Finset ℕ) =>
      (((keep n S).filter fun q => ¬ Nat.Prime (n - q)).card : ℝ)
    let score := fun (n : ℕ) (S : Finset ℕ) (s : ℝ) =>
      let a := (((keep n S).filter fun q => ∃ p ∈ Finset.Icc 2 n,
        Nat.Prime p ∧ n < p ^ 3 ∧ Real.log p ≤ s * Real.log n ∧ p ∣ n - q).card : ℝ)
      min (r n S - 4 * a) (r n S + 30 * a - 10 * d n S)
    let J₀ := Set.Icc (1 / 3 : ℝ) (1 / 2)
    ∃ c : ℝ, 0 < c ∧ ∀ b : ℕ, ∃ k : ℕ, b ≤ k ∧ 11 ≤ k ∧
      let X : ℕ := 2 ^ k
      let L := Real.log X
      let H := ⌈L ^ 2⌉₊
      let lo := (X : ℝ) / 2
      let hi := 3 * ((X : ℝ) + 2 * H) / 4
      let J : Finset ℕ := (Finset.range (X + 2 * H)).filter fun (q : ℕ) => Odd q ∧ lo < (q : ℝ) ∧ (q : ℝ) ≤ hi
      ∃ Q ∈ J.powerset,
        (∀ d ∈ Finset.Icc 1 ⌊Real.log L⌋₊, ∀ a < d,
          ∀ l t : ℝ, lo ≤ l → l ≤ t → t ≤ hi → ∀ e f : Bool,
            let V := Q.filter fun q => q % d = a ∧
              (l < (q : ℝ) ∨ (e = true ∧ l = q)) ∧ ((q : ℝ) < t ∨ (f = true ∧ (q : ℝ) = t))
            let main := if Nat.Coprime a d then (∫ y in l..t, 1 / Real.log y) / (Nat.totient d : ℝ) else 0
            |(V.card : ℝ) - main| ≤ Real.sqrt X * L ^ 2) ∧
        let S := Q ∩ win X
        let T := Q ∩ win (X + 2)
        c * scale X ≤ r X S ∧ r X S = r (X + 2) T ∧ d X S = d (X + 2) T ∧
        (∃ s ∈ J₀, r X S / 10 ≤ score X S s) ∧
        (∃ t ∈ J₀, r X S / 10 ≤ score (X + 2) T t) ∧
        ∀ s ∈ J₀, min (score X S s) (score (X + 2) T s) ≤ -(r X S / 10) := by
  intro win rough scale keep r d score J₀
  -- Obtain unconditional Siegel-Walfisz with A = 12
  obtain ⟨C_sw, hC_sw, c_sw, hc_sw, hsw⟩ :=
    LixiangAnalyticNumberTheory.PrimeDistribution.siegelWalfisz_piAP_sub_logIntegral
      LixiangAnalyticNumberTheory.PrimeDistribution.siegelWalfisz 12 (by norm_num)
  -- Collect all asymptotic thresholds into a single K₀
  have htendX : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have htendL : Tendsto (fun k : ℕ => Real.log ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp htendX
  have hEv : ∀ᶠ k : ℕ in atTop,
      11 ≤ k ∧
      5 ≤ ⌊Real.log (Real.log ((2 ^ k : ℕ) : ℝ))⌋₊ ∧
      1000 ≤ Real.log ((2 ^ k : ℕ) : ℝ) ∧
      200 * (Real.log ((2 ^ k : ℕ) : ℝ)) ^ (12 : ℕ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (1 / 100 : ℝ) ∧
      10 ^ (11 : ℕ) * (Real.log ((2 ^ k : ℕ) : ℝ)) ^ (12 : ℕ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) ∧
      80 * Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) ^ (3 : ℕ) ≤ Real.log ((2 ^ k : ℕ) : ℝ) ∧
      (400 * C_sw + 1) * Real.log ((2 ^ k : ℕ) : ℝ) ^ (8 : ℕ) *
        Real.exp (-(c_sw / 2) * Real.sqrt (Real.log ((2 ^ k : ℕ) : ℝ))) ≤ 1 := by
    filter_upwards
      [Filter.eventually_ge_atTop 11,
       (Real.tendsto_log_atTop.comp htendL).eventually_ge_atTop 5,
       htendL.eventually_ge_atTop 1000,
       eventually_pow_two_log_rpow (A := 200) (r := 1 / 100) (by norm_num),
       eventually_pow_two_log_rpow (A := (10 : ℝ) ^ (11 : ℕ)) (r := 1 / 2) (by norm_num),
       eventually_log_log_cube_le_log,
       eventually_exp_sqrt_dominates (A := 400 * C_sw + 1) (c := c_sw / 2) (by positivity)]
      with k hk11 hll5 hL1000 hpow1 hpow2 hcube hexp
    refine ⟨hk11, Nat.le_floor hll5, hL1000, hpow1, hpow2, hcube, hexp⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hEv
  refine ⟨1 / (10 : ℝ) ^ (10 : ℕ), by positivity, fun b => ?_⟩
  let k : ℕ := 2 * max b K₀ + 1
  have hbk : b ≤ k := by omega
  have hK0k : K₀ ≤ k := by omega
  obtain ⟨hk11, hD5, hL1000, hpow01, hpowhalf, hcube, hexp⟩ := hK₀ k hK0k
  refine ⟨k, hbk, hk11, ?_⟩
  set X : ℕ := 2 ^ k
  set L : ℝ := Real.log (X : ℝ)
  set H : ℕ := ⌈L ^ 2⌉₊
  set lo : ℝ := (X : ℝ) / 2
  set hi : ℝ := 3 * ((X : ℝ) + 2 * H) / 4
  set J : Finset ℕ := (Finset.range (X + 2 * H)).filter fun (q : ℕ) => Odd q ∧ lo < (q : ℝ) ∧ (q : ℝ) ≤ hi
  set D : ℕ := ⌊Real.log L⌋₊
  set M : ℕ := Nat.lcmUpto D
  set W : ℕ := ⌊(1 / 32 : ℝ) * Real.sqrt X * L ^ 3⌋₊
  set L_int : ℕ := X / 2
  set R_int : ℕ := ⌊hi⌋₊ + 1
  set q_lo : ℕ := X / 2 + 3
  set q_hi : ℕ := 3 * X / 4 - 3
  set I_sig : Finset ℕ := Finset.Icc q_lo q_hi
  -- Basic arithmetic consequences of our asymptotic bounds
  have hX_even : 2 ∣ X := dvd_pow_self 2 (by omega : k ≠ 0)
  have hX2_even : 2 ∣ (X + 2) := dvd_add hX_even dvd_rfl
  have hX_mod3 : X % 3 = 2 := two_pow_odd_mod_three (max b K₀)
  have hX_posR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (pow_pos (by norm_num : 0 < 2) k)
  have hX_ge_200 : 200 ≤ X := by
    have : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk11
    omega
  have hL_pos : 0 < L := by linarith
  have hL_ge_1 : 1 ≤ L := by linarith
  have hD_le_logL : (D : ℝ) ≤ Real.log L := Nat.floor_le (Real.log_nonneg hL_ge_1)
  have hlogL_le_L : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
  have hD_le_L : (D : ℝ) ≤ L := hD_le_logL.trans hlogL_le_L
  have hMpos : 0 < M := Nat.lcmUpto_pos D
  have hM_le_L6 : (M : ℝ) ≤ L ^ (6 : ℕ) := lcmUpto_le_rpow_six hL_ge_1
  have hM_le_Dphi : (M : ℝ) ≤ (D : ℝ) * (M.totient : ℝ) := lcmUpto_le_mul_totient D (by omega)
  have hphi_pos : (0 : ℝ) < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hMpos
  have hphi_le_L6 : (M.totient : ℝ) ≤ L ^ (6 : ℕ) :=
    (by exact_mod_cast Nat.totient_le M : (M.totient : ℝ) ≤ (M : ℝ)).trans hM_le_L6
  have hX01_ge : 200 * L ^ (12 : ℕ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) := hpow01
  have hXhalf_ge : (10 : ℝ) ^ (11 : ℕ) * L ^ (12 : ℕ) ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]; exact hpowhalf
  have hsqrt_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_posR
  have hX_eq_sq : (X : ℝ) = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hX_posR.le).symm
  have hL_pow_le : ∀ j ≤ 12, L ^ j ≤ L ^ (12 : ℕ) := fun j hj => pow_le_pow_right₀ hL_ge_1 hj
  have hL12_ge1 : (1 : ℝ) ≤ L ^ (12 : ℕ) := one_le_pow₀ hL_ge_1
  have hH_le : (H : ℝ) ≤ L ^ 2 + 1 := (Nat.ceil_lt_add_one (sq_nonneg L)).le
  have hH_small : (H : ℝ) ≤ (X : ℝ) / 100 := by
    have hL2_le : L ^ 2 + 1 ≤ Real.sqrt X := by
      have := hL_pow_le 2 (by omega)
      linarith [hXhalf_ge, hL12_ge1]
    have hsq_le : Real.sqrt X ≤ (X : ℝ) / 100 := by
      have h100 : (100 : ℝ) ≤ Real.sqrt X := by linarith [hXhalf_ge, hL12_ge1]
      nlinarith [hX_eq_sq, hsqrt_pos]
    linarith
  have hhi_lt_X : hi + 1 < (X : ℝ) := by
    have hX100 : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 100 ≤ X)
    dsimp [hi]
    linarith
  have hR_int_lt_X : R_int < X := by
    have hfl : (⌊hi⌋₊ : ℝ) ≤ hi := Nat.floor_le (by dsimp [hi]; positivity)
    exact_mod_cast (show (R_int : ℝ) < (X : ℝ) by push_cast [R_int]; linarith)
  have hlo_eq : (L_int : ℝ) = lo := by
    dsimp [L_int, lo]
    have : 2 * (X / 2) = X := Nat.mul_div_cancel' hX_even
    have hcast : (2 : ℝ) * ((X / 2 : ℕ) : ℝ) = (X : ℝ) := by exact_mod_cast this
    linarith
  have hlo_ge_2 : 2 ≤ lo := by
    dsimp [lo]
    have hX200 : (200 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge_200
    linarith
  have hhi_lt_R : hi < (R_int : ℝ) := by
    push_cast [R_int]; exact Nat.lt_floor_add_one hi
  have hlog_lo : L / 2 ≤ Real.log lo := by
    dsimp [lo]
    rw [Real.log_div hX_posR.ne' (by norm_num)]
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp zero_lt_two]; linarith [Real.exp_one_gt_d9]
    linarith
  -- W bounds
  have hW_lb : (1 / 64 : ℝ) * Real.sqrt X * L ^ 3 ≤ (W : ℝ) := by
    have hgt : (1 / 32 : ℝ) * Real.sqrt X * L ^ 3 - 1 < (W : ℝ) := Nat.sub_one_lt_floor _
    have hL3_ge1 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hL_ge_1
    have hsq_ge : (64 : ℝ) ≤ Real.sqrt X := by linarith [hXhalf_ge, hL12_ge1]
    have hbig : (64 : ℝ) ≤ Real.sqrt X * L ^ 3 := by nlinarith
    linarith
  have hW_ub : (W : ℝ) ≤ (1 / 32 : ℝ) * Real.sqrt X * L ^ 3 := Nat.floor_le (by positivity)
  have hW_pos : 0 < W := by
    have hL3_ge1 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hL_ge_1
    have hsq_ge : (128 : ℝ) ≤ Real.sqrt X := by linarith [hXhalf_ge, hL12_ge1]
    have h1 : (1 : ℝ) < (W : ℝ) := by nlinarith [hW_lb]
    exact_mod_cast (lt_trans zero_lt_one h1)
  have hRL_diff : X / 4 ≤ R_int - L_int := by
    have hhi_ge : 3 * (X : ℝ) / 4 ≤ hi := by dsimp [hi]; linarith [Nat.cast_nonneg (α := ℝ) H]
    have hR_ge : 3 * X / 4 ≤ R_int := by
      have h1 : (3 * X / 4 : ℕ) ≤ ⌊hi⌋₊ := Nat.le_floor (by
        have h34 : ((3 * X / 4 : ℕ) : ℝ) ≤ 3 * (X : ℝ) / 4 := by
          have := Nat.div_mul_le_self (3 * X) 4
          have hcast : ((3 * X / 4 : ℕ) : ℝ) * 4 ≤ 3 * (X : ℝ) := by exact_mod_cast this
          linarith
        linarith)
      omega
    omega
  have hW_le_RL : W ≤ R_int - L_int := by
    have hW_lt_X4 : (W : ℝ) ≤ (X : ℝ) / 8 := by
      have hL3 : L ^ 3 ≤ Real.sqrt X := by
        have := hL_pow_le 3 (by omega)
        linarith [hXhalf_ge, hL12_ge1]
      nlinarith [hW_ub, hX_eq_sq, hsqrt_pos]
    have hX8 : (X : ℝ) / 8 ≤ ((X / 4 : ℕ) : ℝ) := by
      have hdiv := Nat.div_add_mod X 4
      have hmod := Nat.mod_lt X (by norm_num : 0 < 4)
      have hcast : (4 : ℝ) * ((X / 4 : ℕ) : ℝ) + ((X % 4 : ℕ) : ℝ) = (X : ℝ) := by exact_mod_cast hdiv
      have hmodR : ((X % 4 : ℕ) : ℝ) < 4 := by exact_mod_cast hmod
      have hX200R : (200 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge_200
      linarith
    have hW_le_X4 : W ≤ X / 4 := by exact_mod_cast (hW_lt_X4.trans hX8)
    omega
  -- Block partition & targets
  set N : ℕ := (R_int - L_int) / W
  set pt := blkPt L_int R_int W
  have hN_pos : 0 < N := Nat.div_pos hW_le_RL hW_pos
  have hpt0 : pt 0 = L_int := blkPt_zero hN_pos
  have hptN : pt N = R_int := blkPt_end L_int R_int W
  have hpt_ge_L : ∀ j < N, L_int ≤ pt j := by
    intro j hj
    rw [← hpt0]
    exact blkPt_mono (L_int := L_int) (R_int := R_int) hW_pos (by dsimp [N] at hj; omega) (Nat.zero_le j)
  have hpt_le_R : ∀ j < N, pt (j + 1) ≤ R_int := by
    intro j hj
    rw [← hptN]
    exact blkPt_mono (L_int := L_int) (R_int := R_int) hW_pos le_rfl (by dsimp [N] at hj; omega)
  let T_cum : ℕ → ℕ := fun j =>
    ⌊(∫ y in (L_int : ℝ)..(pt j : ℝ), 1 / Real.log y) / (M.totient : ℝ)⌋₊
  let target : ℕ → ℕ := fun j => T_cum (j + 1) - T_cum j
  let cap : ℕ → ℕ := fun j => target j / 3
  -- Target lower and upper bounds
  have hW_div_phiL : 100 ≤ (W : ℝ) / ((M.totient : ℝ) * L) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 100 * ((M.totient : ℝ) * L) ≤ 100 * L ^ (7 : ℕ) := by
      have : (M.totient : ℝ) * L ≤ L ^ (6 : ℕ) * L := mul_le_mul_of_nonneg_right hphi_le_L6 hL_pos.le
      have hL7 : L ^ (6 : ℕ) * L = L ^ (7 : ℕ) := by ring
      linarith only [this, hL7]
    have h2 : 100 * L ^ (7 : ℕ) ≤ (1 / 64 : ℝ) * Real.sqrt X * L ^ 3 := by
      have hL4 : 6400 * L ^ (4 : ℕ) ≤ Real.sqrt X := by
        have := hL_pow_le 4 (by omega)
        linarith only [hXhalf_ge, this, hL12_ge1]
      have hmul := mul_le_mul_of_nonneg_right hL4 (pow_nonneg hL_pos.le 3)
      have heq1 : 100 * L ^ (7 : ℕ) = (1 / 64 : ℝ) * (6400 * L ^ (4 : ℕ) * L ^ 3) := by ring
      have heq2 : (1 / 64 : ℝ) * Real.sqrt X * L ^ 3 = (1 / 64 : ℝ) * (Real.sqrt X * L ^ 3) := by ring
      linarith only [hmul, heq1, heq2]
    linarith only [h1, h2, hW_lb]
  have htarget_bounds : ∀ j < N,
      (W : ℝ) / (2 * (M.totient : ℝ) * L) ≤ (target j : ℝ) ∧
      (target j : ℝ) ≤ 5 * (W : ℝ) / ((M.totient : ℝ) * L) := by
    intro j hj
    have hL_le_j : (L_int : ℝ) ≤ (pt j : ℝ) := by exact_mod_cast hpt_ge_L j hj
    have hj_le_j1 : (pt j : ℝ) ≤ (pt (j + 1) : ℝ) := by
      exact_mod_cast blkPt_mono hW_pos hj (Nat.le_succ j)
    have hj1_lt_X : (pt (j + 1) : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast ((hpt_le_R j hj).trans hR_int_lt_X.le)
    have hI_diff : (∫ y in (L_int : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y) -
        (∫ y in (L_int : ℝ)..(pt j : ℝ), 1 / Real.log y) =
        ∫ y in (pt j : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y := by
      have h1 := intervalIntegrable_one_div_log (by linarith : 1 < (L_int : ℝ)) hL_le_j
      have h2 := intervalIntegrable_one_div_log (by linarith : 1 < (pt j : ℝ)) hj_le_j1
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hI_lb : (W : ℝ) / L ≤ ∫ y in (pt j : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y := by
      have hstep : (W : ℝ) ≤ (pt (j + 1) : ℝ) - (pt j : ℝ) := by
        have hb := (blkPt_step_bounds hW_pos hj).1
        have hle := blkPt_mono hW_pos hj (Nat.le_succ j)
        rw [← Nat.cast_sub hle]; exact_mod_cast hb
      calc (W : ℝ) / L
          ≤ ((pt (j + 1) : ℝ) - (pt j : ℝ)) / Real.log (pt (j + 1) : ℝ) :=
            div_le_div₀ (by positivity) hstep (Real.log_pos (by linarith))
              (Real.log_le_log (by linarith) hj1_lt_X)
        _ ≤ ∫ y in (pt j : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y :=
            integral_one_div_log_ge (by linarith) hj_le_j1
    have hI_ub : ∫ y in (pt j : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y ≤ 4 * (W : ℝ) / L := by
      have hstep : (pt (j + 1) : ℝ) - (pt j : ℝ) ≤ 2 * (W : ℝ) := by
        have hb := (blkPt_step_bounds hW_pos hj).2
        have hle := blkPt_mono hW_pos hj (Nat.le_succ j)
        rw [← Nat.cast_sub hle]; exact_mod_cast hb
      have hlogj : L / 2 ≤ Real.log (pt j : ℝ) :=
        hlog_lo.trans (Real.log_le_log (by linarith) (hlo_eq ▸ hL_le_j))
      calc ∫ y in (pt j : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y
          ≤ ((pt (j + 1) : ℝ) - (pt j : ℝ)) / Real.log (pt j : ℝ) :=
            integral_one_div_log_le (by linarith) hj_le_j1
        _ ≤ (2 * (W : ℝ)) / (L / 2) := div_le_div₀ (by positivity) hstep (by positivity) hlogj
        _ = 4 * (W : ℝ) / L := by ring
    have hT_le : T_cum j ≤ T_cum (j + 1) := by
      apply Nat.floor_mono
      refine div_le_div_of_nonneg_right ?_ hphi_pos.le
      linarith [integral_one_div_log_nonneg (by linarith : 1 < (pt j : ℝ)) hj_le_j1]
    have hfl1_le := Nat.floor_le (div_nonneg
      (integral_one_div_log_nonneg (by linarith : 1 < (L_int : ℝ)) (hL_le_j.trans hj_le_j1)) hphi_pos.le)
    have hfl1_gt := Nat.sub_one_lt_floor
      ((∫ y in (L_int : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y) / (M.totient : ℝ))
    have hfl0_le := Nat.floor_le (div_nonneg
      (integral_one_div_log_nonneg (by linarith : 1 < (L_int : ℝ)) hL_le_j) hphi_pos.le)
    have hfl0_gt := Nat.sub_one_lt_floor
      ((∫ y in (L_int : ℝ)..(pt j : ℝ), 1 / Real.log y) / (M.totient : ℝ))
    have hcast_t : (target j : ℝ) = (T_cum (j + 1) : ℝ) - (T_cum j : ℝ) := Nat.cast_sub hT_le
    rw [hcast_t]
    have hdiv_eq : (∫ y in (L_int : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y) / (M.totient : ℝ) -
        (∫ y in (L_int : ℝ)..(pt j : ℝ), 1 / Real.log y) / (M.totient : ℝ) =
        (∫ y in (pt j : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y) / (M.totient : ℝ) := by
      rw [← sub_div, hI_diff]
    have hdiv_lb : (W : ℝ) / ((M.totient : ℝ) * L) ≤
        (∫ y in (pt j : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y) / (M.totient : ℝ) := by
      rw [show (W : ℝ) / ((M.totient : ℝ) * L) = ((W : ℝ) / L) / (M.totient : ℝ) by ring]
      exact div_le_div_of_nonneg_right hI_lb hphi_pos.le
    have hdiv_ub : (∫ y in (pt j : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y) / (M.totient : ℝ) ≤
        4 * (W : ℝ) / ((M.totient : ℝ) * L) := by
      rw [show 4 * (W : ℝ) / ((M.totient : ℝ) * L) = (4 * (W : ℝ) / L) / (M.totient : ℝ) by ring]
      exact div_le_div_of_nonneg_right hI_ub hphi_pos.le
    constructor
    · have : (W : ℝ) / (2 * (M.totient : ℝ) * L) = (1 / 2) * ((W : ℝ) / ((M.totient : ℝ) * L)) := by ring
      linarith
    · have : 5 * (W : ℝ) / ((M.totient : ℝ) * L) = 4 * (W : ℝ) / ((M.totient : ℝ) * L) +
          (W : ℝ) / ((M.totient : ℝ) * L) := by ring
      linarith
  have hcap_lb : ∀ j < N, 12500 * (W : ℝ) / ((M.totient : ℝ) * L) ≤ 200000 * (cap j : ℝ) := by
    intro j hj
    have ht := (htarget_bounds j hj).1
    have hcap_ge : (target j : ℝ) / 3 - 1 ≤ (cap j : ℝ) := by
      have hdiv := Nat.div_add_mod (target j) 3
      have hmod := Nat.mod_lt (target j) (by norm_num : 0 < 3)
      have hcast : (3 : ℝ) * (cap j : ℝ) + ((target j % 3 : ℕ) : ℝ) = (target j : ℝ) := by exact_mod_cast hdiv
      have hmodR : ((target j % 3 : ℕ) : ℝ) < 3 := by exact_mod_cast hmod
      linarith
    have h12 : (W : ℝ) / (2 * (M.totient : ℝ) * L) = (1 / 2) * ((W : ℝ) / ((M.totient : ℝ) * L)) := by ring
    have h12500 : 12500 * (W : ℝ) / ((M.totient : ℝ) * L) = 12500 * ((W : ℝ) / ((M.totient : ℝ) * L)) := by ring
    linarith only [ht, hcap_ge, hW_div_phiL, h12, h12500]
  -- Pick background primes p₀, p₁ via Bertrand's postulate
  obtain ⟨p₀, hp0_pr, hp0_gt, hp0_le⟩ := Nat.exists_prime_lt_and_le_two_mul D (by omega)
  obtain ⟨p₁, hp1_pr, hp1_gt, hp1_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * D) (by omega)
  have hp0_cop_M : p₀.Coprime M := by
    rw [hp0_pr.coprime_iff_not_dvd]
    intro hdvd
    have hmem := Nat.mem_primeFactors.mpr ⟨hp0_pr, hdvd, hMpos.ne'⟩
    rw [Nat.primeFactors_lcmUpto] at hmem
    have := Nat.le_of_mem_primesLE hmem
    omega
  have hp1_cop_M : p₁.Coprime M := by
    rw [hp1_pr.coprime_iff_not_dvd]
    intro hdvd
    have hmem := Nat.mem_primeFactors.mpr ⟨hp1_pr, hdvd, hMpos.ne'⟩
    rw [Nat.primeFactors_lcmUpto] at hmem
    have := Nat.le_of_mem_primesLE hmem
    omega
  have hp0_cop_p1 : p₀.Coprime p₁ := (Nat.coprime_primes hp0_pr hp1_pr).mpr (by omega)
  have hp01_cop_M : (p₀ * p₁).Coprime M := hp0_cop_M.mul_left hp1_cop_M
  -- Background pool B inside Finset.Ico L_int R_int
  let B : Finset ℕ := (Finset.Ico L_int R_int).filter fun q =>
    q.Coprime M ∧ p₀ ∣ (X - q) ∧ p₁ ∣ (X + 2 - q)
  have hB_cell_ge : ∀ j < N, ∀ a ∈ Finset.range M, a.Coprime M →
      target j ≤ ((B ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a)).card := by
    intro j hj a ha hcop_a
    rw [Finset.mem_range] at ha
    -- CRT for r ≡ a [MOD M], r ≡ X [MOD p₀], r ≡ X + 2 [MOD p₁]
    let crt01 := Nat.chineseRemainder hp0_cop_p1 X (X + 2)
    let crtAll := Nat.chineseRemainder hp01_cop_M.symm a crt01.1
    set Qmod := M * (p₀ * p₁)
    have hQmod_pos : 0 < Qmod := Nat.mul_pos hMpos (Nat.mul_pos hp0_pr.pos hp1_pr.pos)
    let r0 := crtAll.1 % Qmod
    have hr0_lt : r0 < Qmod := Nat.mod_lt _ hQmod_pos
    have hsub_B : (Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % Qmod = r0) ⊆
        (B ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_Ico] at hq
      have hq_lt_R : q < R_int := lt_of_lt_of_le hq.1.2 (hpt_le_R j hj)
      have hq_ge_L : L_int ≤ q := (hpt_ge_L j hj).trans hq.1.1
      have hq_lt_X : q < X := lt_trans hq_lt_R hR_int_lt_X
      have hmodM : q % M = a := by
        have h1 : q ≡ crtAll.1 [MOD M] := by
          have hq1 : q ≡ r0 [MOD Qmod] := by rw [Nat.ModEq, hq.2, Nat.mod_eq_of_lt hr0_lt]
          have hq2 : r0 ≡ crtAll.1 [MOD Qmod] := Nat.mod_modEq _ _
          exact (hq1.trans hq2).of_dvd (dvd_mul_right M (p₀ * p₁))
        have h2 : q ≡ a [MOD M] := h1.trans crtAll.2.1
        rw [Nat.ModEq, Nat.mod_eq_of_lt ha] at h2
        exact h2
      have hmodp0 : q ≡ X [MOD p₀] := by
        have h1 : q ≡ crtAll.1 [MOD (p₀ * p₁)] := by
          have hq1 : q ≡ r0 [MOD Qmod] := by rw [Nat.ModEq, hq.2, Nat.mod_eq_of_lt hr0_lt]
          have hq2 : r0 ≡ crtAll.1 [MOD Qmod] := Nat.mod_modEq _ _
          exact (hq1.trans hq2).of_dvd (dvd_mul_left (p₀ * p₁) M)
        have h2 : q ≡ crt01.1 [MOD (p₀ * p₁)] := h1.trans crtAll.2.2
        exact (h2.of_dvd (dvd_mul_right p₀ p₁)).trans crt01.2.1
      have hmodp1 : q ≡ X + 2 [MOD p₁] := by
        have h1 : q ≡ crtAll.1 [MOD (p₀ * p₁)] := by
          have hq1 : q ≡ r0 [MOD Qmod] := by rw [Nat.ModEq, hq.2, Nat.mod_eq_of_lt hr0_lt]
          have hq2 : r0 ≡ crtAll.1 [MOD Qmod] := Nat.mod_modEq _ _
          exact (hq1.trans hq2).of_dvd (dvd_mul_left (p₀ * p₁) M)
        have h2 : q ≡ crt01.1 [MOD (p₀ * p₁)] := h1.trans crtAll.2.2
        exact (h2.of_dvd (dvd_mul_left p₁ p₀)).trans crt01.2.2
      have hdvd0 : p₀ ∣ (X - q) :=
        (Nat.modEq_iff_dvd' hq_lt_X.le).mp hmodp0
      have hdvd1 : p₁ ∣ (X + 2 - q) :=
        (Nat.modEq_iff_dvd' (by omega : q ≤ X + 2)).mp hmodp1
      simp only [Finset.mem_filter, Finset.mem_inter, B, Finset.mem_Ico]
      refine ⟨⟨⟨⟨hq_ge_L, hq_lt_R⟩, ?_, hdvd0, hdvd1⟩, hq.1⟩, hmodM⟩
      exact coprime_mod_left_iff.mp (hmodM.symm ▸ hcop_a)
    have hcard_crt : (pt (j + 1) - pt j) / Qmod ≤
        ((B ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a)).card :=
      (card_Ico_mod_ge hQmod_pos hr0_lt).trans (Finset.card_le_card hsub_B)
    refine le_trans ?_ hcard_crt
    have hQmod_ub : (Qmod : ℝ) ≤ 8 * (D : ℝ) ^ (3 : ℕ) * (M.totient : ℝ) := by
      have hp0R : (p₀ : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hp0_le
      have hp1R : (p₁ : ℝ) ≤ 4 * (D : ℝ) := by exact_mod_cast (show p₁ ≤ 4 * D by omega)
      have h1 : (Qmod : ℝ) = (M : ℝ) * ((p₀ : ℝ) * (p₁ : ℝ)) := by push_cast [Qmod]; ring
      rw [h1]
      calc (M : ℝ) * ((p₀ : ℝ) * (p₁ : ℝ))
          ≤ ((D : ℝ) * (M.totient : ℝ)) * ((2 * (D : ℝ)) * (4 * (D : ℝ))) := by gcongr
        _ = 8 * (D : ℝ) ^ (3 : ℕ) * (M.totient : ℝ) := by ring
    have h8D3_le : 8 * (D : ℝ) ^ (3 : ℕ) ≤ L / 10 := by
      have hD3 : (D : ℝ) ^ (3 : ℕ) ≤ Real.log L ^ (3 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg D) hD_le_logL 3
      linarith
    have hQmod_le_L : (Qmod : ℝ) ≤ (M.totient : ℝ) * L / 10 := by
      calc (Qmod : ℝ) ≤ 8 * (D : ℝ) ^ (3 : ℕ) * (M.totient : ℝ) := hQmod_ub
        _ ≤ (L / 10) * (M.totient : ℝ) := mul_le_mul_of_nonneg_right h8D3_le hphi_pos.le
        _ = (M.totient : ℝ) * L / 10 := by ring
    have hdiv_ge : (target j : ℝ) ≤ (((pt (j + 1) - pt j) / Qmod : ℕ) : ℝ) := by
      have hstep : (W : ℝ) ≤ ((pt (j + 1) - pt j : ℕ) : ℝ) := by exact_mod_cast (blkPt_step_bounds hW_pos hj).1
      have hfl : ((pt (j + 1) - pt j : ℕ) : ℝ) / (Qmod : ℝ) - 1 <
          (((pt (j + 1) - pt j) / Qmod : ℕ) : ℝ) := by
        have hdiv := Nat.div_add_mod (pt (j + 1) - pt j) Qmod
        have hmod := Nat.mod_lt (pt (j + 1) - pt j) hQmod_pos
        have hcast : (Qmod : ℝ) * (((pt (j + 1) - pt j) / Qmod : ℕ) : ℝ) +
            (((pt (j + 1) - pt j) % Qmod : ℕ) : ℝ) = ((pt (j + 1) - pt j : ℕ) : ℝ) := by exact_mod_cast hdiv
        have hmodR : (((pt (j + 1) - pt j) % Qmod : ℕ) : ℝ) < (Qmod : ℝ) := by exact_mod_cast hmod
        have hQposR : (0 : ℝ) < (Qmod : ℝ) := by exact_mod_cast hQmod_pos
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hQposR]
        nlinarith
      have hratio : 10 * (W : ℝ) / ((M.totient : ℝ) * L) ≤
          ((pt (j + 1) - pt j : ℕ) : ℝ) / (Qmod : ℝ) := by
        calc 10 * (W : ℝ) / ((M.totient : ℝ) * L)
            = (W : ℝ) / ((M.totient : ℝ) * L / 10) := by ring
          _ ≤ ((pt (j + 1) - pt j : ℕ) : ℝ) / (Qmod : ℝ) :=
              div_le_div₀ (by positivity) hstep (by exact_mod_cast hQmod_pos) hQmod_le_L
      have ht_ub := (htarget_bounds j hj).2
      have h5 : 5 * (W : ℝ) / ((M.totient : ℝ) * L) = 5 * ((W : ℝ) / ((M.totient : ℝ) * L)) := by ring
      have h10 : 10 * (W : ℝ) / ((M.totient : ℝ) * L) = 10 * ((W : ℝ) / ((M.totient : ℝ) * L)) := by ring
      linarith only [hfl, hratio, ht_ub, hW_div_phiL, h5, h10]
    exact_mod_cast hdiv_ge
  -- Common analytic hypotheses for both n = X and n = X + 2
  have hlogX2_le : Real.log ((X + 2 : ℕ) : ℝ) ≤ 2 * L := by
    have hle : ((X + 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ (2 : ℕ) := by
      have : (200 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge_200
      push_cast; nlinarith
    calc Real.log ((X + 2 : ℕ) : ℝ) ≤ Real.log ((X : ℝ) ^ (2 : ℕ)) :=
          Real.log_le_log (by positivity) hle
      _ = 2 * L := by rw [Real.log_pow]; push_cast; rfl
  have hlogX_le_X2 : L ≤ Real.log ((X + 2 : ℕ) : ℝ) :=
    Real.log_le_log hX_posR (by push_cast; linarith)
  -- Helper proving all analytic hypotheses for n ∈ {X, X + 2}
  have hcommon_n : ∀ n : ℕ, X ≤ n → n ≤ X + 2 →
      Real.log n ≤ 2 * L ∧
      L ≤ Real.log n ∧
      (4 * D : ℝ) < (n : ℝ) ^ (34 / 100 : ℝ) ∧
      ((n : ℝ) ^ (34 / 100 : ℝ)) ^ (3 : ℕ) > (n : ℝ) ∧
      2 ≤ (n : ℝ) ^ (34 / 100 : ℝ) ∧
      (n : ℝ) ^ (1 / 2 : ℝ) < ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ) ∧
      2 ≤ ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ) ∧
      (M : ℝ) ≤ Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ)) ^ (12 : ℝ) ∧
      (M : ℝ) ≤ Real.log ((n - q_hi : ℕ) : ℝ) ^ (12 : ℝ) ∧
      2 * C_sw * (M.totient : ℝ) * L *
        Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ)))) ≤ 1 / 40 ∧
      2 * C_sw * (M.totient : ℝ) * L *
        Real.exp (-c_sw * Real.sqrt (Real.log ((n - q_hi : ℕ) : ℝ))) ≤ 1 / 40 ∧
      6 * C_sw * Real.exp (-c_sw * Real.sqrt ((34 / 100 : ℝ) * Real.log n)) ≤ 1 / (2 * Real.log n) ∧
      4 ≤ ⌊(2 / 100 : ℝ) * Real.log n / Real.log 2⌋₊ ∧
      Real.exp (1 / 100 * L) ≤ (W : ℝ) / ((n : ℝ) ^ (48 / 100 : ℝ) * (M : ℝ)) ∧
      Real.exp (1 / 100 * L) ≤ (W : ℝ) / (M : ℝ) ∧
      (1 / 2 : ℝ) * Real.log n < Real.log ((n - q_hi : ℕ) : ℝ) := by
    intro n hXn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge_1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_ge_X : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast hXn
    have hn_le_2X : (n : ℝ) ≤ 2 * (X : ℝ) := by
      have : n ≤ 2 * X := by omega
      exact_mod_cast this
    have hlogn_le : Real.log n ≤ 2 * L :=
      (Real.log_le_log hn_pos (by exact_mod_cast hn2)).trans hlogX2_le
    have hlogn_ge : L ≤ Real.log n := Real.log_le_log hX_posR hn_ge_X
    have hX01_ge200 : 200 ≤ (X : ℝ) ^ (1 / 100 : ℝ) := by
      linarith only [hX01_ge, hL12_ge1]
    have hX01_le_n01 : (X : ℝ) ^ (1 / 100 : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow hX_posR.le hn_ge_X (by norm_num)
    have h4D_lt : (4 * D : ℝ) < (n : ℝ) ^ (34 / 100 : ℝ) := by
      have h1 : (4 * D : ℝ) < 200 * L ^ (12 : ℕ) := by
        have hL12 : L ≤ L ^ (12 : ℕ) := le_self_pow₀ hL_ge_1 (by norm_num)
        linarith only [hD_le_L, hL12, hL1000]
      have h2 : (X : ℝ) ^ (1 / 100 : ℝ) ≤ (n : ℝ) ^ (34 / 100 : ℝ) :=
        hX01_le_n01.trans (Real.rpow_le_rpow_of_exponent_le hn_ge_1 (by norm_num))
      linarith only [h1, hX01_ge, h2]
    have hcube34 : (n : ℝ) < ((n : ℝ) ^ (34 / 100 : ℝ)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < n)) (by norm_num)
    have h2_le_34 : 2 ≤ (n : ℝ) ^ (34 / 100 : ℝ) := by
      have hD5R : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD5
      linarith only [hD5R, h4D_lt]
    have hnq_ge_n5 : (n : ℝ) / 5 ≤ ((n - q_hi : ℕ) : ℝ) := by
      have hnat : n ≤ 5 * (n - q_hi) := by omega
      have hcast : (n : ℝ) ≤ 5 * ((n - q_hi : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [hcast]
    have hq_div_ge : (n : ℝ) ^ (51 / 100 : ℝ) ≤ ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ) := by
      have h1 : (n : ℝ) ^ (51 / 100 : ℝ) * (n : ℝ) ^ (48 / 100 : ℝ) = (n : ℝ) ^ (99 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      rw [le_div_iff₀ (by positivity), h1]
      have h2 : (n : ℝ) ^ (99 / 100 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h5 : (5 : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by linarith only [hX01_ge200, hX01_le_n01]
      have h3 : (n : ℝ) ^ (99 / 100 : ℝ) ≤ (n : ℝ) / 5 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5)]
        calc (n : ℝ) ^ (99 / 100 : ℝ) * 5 ≤ (n : ℝ) ^ (99 / 100 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = (n : ℝ) := h2
      linarith only [h3, hnq_ge_n5]
    have hp2_gt : (n : ℝ) ^ (1 / 2 : ℝ) < ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ) := by
      have hlt : (n : ℝ) ^ (1 / 2 : ℝ) < (n : ℝ) ^ (51 / 100 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < n)) (by norm_num)
      exact lt_of_lt_of_le hlt hq_div_ge
    have h2_le_qdiv : 2 ≤ ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ) := by
      have h1 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
        h2_le_34.trans (Real.rpow_le_rpow_of_exponent_le hn_ge_1 (by norm_num))
      linarith only [h1, hp2_gt]
    have hlog_qdiv_ge : (1 / 2 : ℝ) * L ≤ Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ)) := by
      have h1 : Real.log ((n : ℝ) ^ (51 / 100 : ℝ)) ≤
          Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ)) :=
        Real.log_le_log (by positivity) hq_div_ge
      rw [Real.log_rpow hn_pos] at h1
      linarith only [h1, hlogn_ge, hL_pos]
    have hqdiv_le_q : ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ) ≤ ((n - q_hi : ℕ) : ℝ) :=
      div_le_self (Nat.cast_nonneg _) (Real.one_le_rpow hn_ge_1 (by norm_num))
    have hlog_q_ge : (1 / 2 : ℝ) * L ≤ Real.log ((n - q_hi : ℕ) : ℝ) :=
      hlog_qdiv_ge.trans (Real.log_le_log (by linarith only [h2_le_qdiv]) hqdiv_le_q)
    have hM_log_qdiv : (M : ℝ) ≤ Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ)) ^ (12 : ℝ) := by
      have h1 : L ^ (6 : ℕ) ≤ ((1 / 2 : ℝ) * L) ^ (12 : ℕ) := by
        have hL6 : (4096 : ℝ) ≤ L ^ (6 : ℕ) := by
          have : (1000 : ℝ) ^ (6 : ℕ) ≤ L ^ (6 : ℕ) := pow_le_pow_left₀ (by norm_num) hL1000 6
          norm_num at this; linarith only [this]
        calc L ^ (6 : ℕ) ≤ (L ^ (6 : ℕ) / 4096) * L ^ (6 : ℕ) := by
              have : 1 ≤ L ^ (6 : ℕ) / 4096 := (one_le_div (by norm_num)).mpr hL6
              exact le_mul_of_one_le_left (pow_nonneg hL_pos.le 6) this
          _ = ((1 / 2 : ℝ) * L) ^ (12 : ℕ) := by ring
      calc (M : ℝ) ≤ L ^ (6 : ℕ) := hM_le_L6
        _ ≤ ((1 / 2 : ℝ) * L) ^ (12 : ℕ) := h1
        _ = ((1 / 2 : ℝ) * L) ^ (12 : ℝ) := by norm_cast
        _ ≤ Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ)) ^ (12 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hlog_qdiv_ge (by norm_num)
    have hM_log_q : (M : ℝ) ≤ Real.log ((n - q_hi : ℕ) : ℝ) ^ (12 : ℝ) :=
      hM_log_qdiv.trans (Real.rpow_le_rpow (by linarith only [hlog_qdiv_ge, hL_pos])
        (Real.log_le_log (by linarith only [h2_le_qdiv]) hqdiv_le_q) (by norm_num))
    -- Exponential error bounds from hexp
    have hsqrt_half : (1 / 2 : ℝ) * Real.sqrt L ≤ Real.sqrt ((1 / 2 : ℝ) * L) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hL_pos.le]; linarith only [hL_pos]
    have hsqrt_34 : (1 / 2 : ℝ) * Real.sqrt L ≤ Real.sqrt ((34 / 100 : ℝ) * Real.log n) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hL_pos.le]; linarith only [hlogn_ge, hL_pos]
    have herr_qdiv : 2 * C_sw * (M.totient : ℝ) * L *
        Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ)))) ≤ 1 / 40 := by
      have hexp_le : Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ)))) ≤
          Real.exp (-(c_sw / 2) * Real.sqrt L) := by
        refine Real.exp_le_exp.mpr ?_
        have hrt := hsqrt_half.trans (Real.sqrt_le_sqrt hlog_qdiv_ge)
        have hmul := mul_le_mul_of_nonpos_left hrt (by linarith only [hc_sw] : -c_sw ≤ 0)
        linarith only [hmul]
      have hL7_le : L ^ (7 : ℕ) ≤ L ^ (8 : ℕ) := pow_le_pow_right₀ hL_ge_1 (by norm_num)
      calc 2 * C_sw * (M.totient : ℝ) * L *
            Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ))))
          ≤ 2 * C_sw * L ^ (6 : ℕ) * L * Real.exp (-(c_sw / 2) * Real.sqrt L) := by gcongr
        _ = 2 * C_sw * L ^ (7 : ℕ) * Real.exp (-(c_sw / 2) * Real.sqrt L) := by ring
        _ ≤ (1 / 40) * ((400 * C_sw + 1) * L ^ (8 : ℕ) * Real.exp (-(c_sw / 2) * Real.sqrt L)) := by
            have hepos := (Real.exp_pos (-(c_sw / 2) * Real.sqrt L)).le
            have hL8_nn : 0 ≤ L ^ (8 : ℕ) := pow_nonneg hL_pos.le 8
            have h78 : 2 * C_sw * L ^ (7 : ℕ) ≤ 2 * C_sw * L ^ (8 : ℕ) :=
              mul_le_mul_of_nonneg_left hL7_le (by positivity)
            have h1 : 2 * C_sw * L ^ (7 : ℕ) ≤ (1 / 40) * ((400 * C_sw + 1) * L ^ (8 : ℕ)) := by
              have hC8 : 0 ≤ C_sw * L ^ (8 : ℕ) := mul_nonneg hC_sw.le hL8_nn
              linarith only [h78, hL8_nn, hC8]
            have hmul := mul_le_mul_of_nonneg_right h1 hepos
            linarith only [hmul]
        _ ≤ 1 / 40 := by linarith only [hexp]
    have herr_q : 2 * C_sw * (M.totient : ℝ) * L *
        Real.exp (-c_sw * Real.sqrt (Real.log ((n - q_hi : ℕ) : ℝ))) ≤ 1 / 40 := by
      refine le_trans ?_ herr_qdiv
      have hrt := Real.sqrt_le_sqrt (Real.log_le_log (by linarith only [h2_le_qdiv]) hqdiv_le_q)
      have hexp1 : Real.exp (-c_sw * Real.sqrt (Real.log ((n - q_hi : ℕ) : ℝ))) ≤
          Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ)))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hrt (by linarith only [hc_sw]))
      gcongr
    have herr_34 : 6 * C_sw * Real.exp (-c_sw * Real.sqrt ((34 / 100 : ℝ) * Real.log n)) ≤
        1 / (2 * Real.log n) := by
      rw [le_div_iff₀ (by linarith only [hlogn_ge, hL_pos])]
      have hexp_le : Real.exp (-c_sw * Real.sqrt ((34 / 100 : ℝ) * Real.log n)) ≤
          Real.exp (-(c_sw / 2) * Real.sqrt L) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonpos_left hsqrt_34 (by linarith only [hc_sw] : -c_sw ≤ 0)
        linarith only [hmul]
      calc 6 * C_sw * Real.exp (-c_sw * Real.sqrt ((34 / 100 : ℝ) * Real.log n)) * (2 * Real.log n)
          ≤ 6 * C_sw * Real.exp (-(c_sw / 2) * Real.sqrt L) * (2 * (2 * L)) := by gcongr
        _ = 24 * C_sw * L * Real.exp (-(c_sw / 2) * Real.sqrt L) := by ring
        _ ≤ (400 * C_sw + 1) * L ^ (8 : ℕ) * Real.exp (-(c_sw / 2) * Real.sqrt L) := by
            have hL18 : L ≤ L ^ (8 : ℕ) := le_self_pow₀ hL_ge_1 (by norm_num)
            have hepos := (Real.exp_pos (-(c_sw / 2) * Real.sqrt L)).le
            have h24 : 24 * C_sw * L ≤ 24 * C_sw * L ^ (8 : ℕ) :=
              mul_le_mul_of_nonneg_left hL18 (by positivity)
            have hL8_nn : 0 ≤ L ^ (8 : ℕ) := pow_nonneg hL_pos.le 8
            have hC8 : 0 ≤ C_sw * L ^ (8 : ℕ) := mul_nonneg hC_sw.le hL8_nn
            have h1 : 24 * C_sw * L ≤ (400 * C_sw + 1) * L ^ (8 : ℕ) := by linarith only [h24, hL8_nn, hC8]
            exact mul_le_mul_of_nonneg_right h1 hepos
        _ ≤ 1 := hexp
    have hR4 : 4 ≤ ⌊(2 / 100 : ℝ) * Real.log n / Real.log 2⌋₊ := by
      apply Nat.le_floor
      have hlog2_lt : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp zero_lt_two]; linarith only [Real.exp_one_gt_d9]
      rw [le_div_iff₀ (Real.log_pos one_lt_two)]
      linarith only [hlog2_lt, hlogn_ge, hL1000]
    -- Brun-Titchmarsh argument bound
    have hbt_semi : Real.exp (1 / 100 * L) ≤ (W : ℝ) / ((n : ℝ) ^ (48 / 100 : ℝ) * (M : ℝ)) := by
      have hexp_eq : Real.exp (1 / 100 * L) = (X : ℝ) ^ (1 / 100 : ℝ) := by
        dsimp only [L]
        rw [Real.rpow_def_of_pos hX_posR, mul_comm]
      rw [hexp_eq, le_div_iff₀ (by positivity)]
      have hn48_le : (n : ℝ) ^ (48 / 100 : ℝ) ≤ 2 * (X : ℝ) ^ (48 / 100 : ℝ) := by
        calc (n : ℝ) ^ (48 / 100 : ℝ) ≤ (2 * (X : ℝ)) ^ (48 / 100 : ℝ) :=
              Real.rpow_le_rpow hn_pos.le hn_le_2X (by norm_num)
          _ = (2 : ℝ) ^ (48 / 100 : ℝ) * (X : ℝ) ^ (48 / 100 : ℝ) :=
              Real.mul_rpow (by norm_num) hX_posR.le
          _ ≤ 2 * (X : ℝ) ^ (48 / 100 : ℝ) := by
              have h2le : (2 : ℝ) ^ (48 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              rw [Real.rpow_one] at h2le
              exact mul_le_mul_of_nonneg_right h2le (by positivity)
      have hpow_prod : (X : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (48 / 100 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) =
          Real.sqrt X := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX_posR, ← Real.rpow_add hX_posR]
        norm_num
      have hM_le_X01 : 128 * (M : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) * L ^ 3 := by
        have hL6 := hL_pow_le 6 (by omega)
        have h1 : 128 * (M : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) := by
          linarith only [hM_le_L6, hL6, hX01_ge, hL12_ge1]
        exact h1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL_ge_1))
      calc (X : ℝ) ^ (1 / 100 : ℝ) * ((n : ℝ) ^ (48 / 100 : ℝ) * (M : ℝ))
          ≤ (X : ℝ) ^ (1 / 100 : ℝ) * ((2 * (X : ℝ) ^ (48 / 100 : ℝ)) * (M : ℝ)) := by gcongr
        _ = (1 / 64 : ℝ) * ((X : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (48 / 100 : ℝ)) * (128 * (M : ℝ)) := by ring
        _ ≤ (1 / 64 : ℝ) * ((X : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (48 / 100 : ℝ)) *
              ((X : ℝ) ^ (1 / 100 : ℝ) * L ^ 3) := by gcongr
        _ = (1 / 64 : ℝ) * Real.sqrt X * L ^ 3 := by rw [← hpow_prod]; ring
        _ ≤ (W : ℝ) := hW_lb
    have hbt_prime : Real.exp (1 / 100 * L) ≤ (W : ℝ) / (M : ℝ) := by
      refine hbt_semi.trans ?_
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (48 / 100 : ℝ) := Real.one_le_rpow hn_ge_1 (by norm_num)
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg W) (by exact_mod_cast hMpos)
        (le_mul_of_one_le_left (Nat.cast_nonneg M) h1)
    have hlogq_gt_half : (1 / 2 : ℝ) * Real.log n < Real.log ((n - q_hi : ℕ) : ℝ) := by
      have h1 : Real.log ((n : ℝ) / 5) ≤ Real.log ((n - q_hi : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) hnq_ge_n5
      rw [Real.log_div hn_pos.ne' (by norm_num)] at h1
      have hlog5 : Real.log 5 < 5 := (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)).trans_lt (by norm_num)
      linarith
    exact ⟨hlogn_le, hlogn_ge, h4D_lt, hcube34, h2_le_34, hp2_gt, h2_le_qdiv, hM_log_qdiv,
      hM_log_q, herr_qdiv, herr_q, herr_34, hR4, hbt_semi, hbt_prime, hlogq_gt_half⟩
  have hcX := hcommon_n X le_rfl (by omega)
  have hcT := hcommon_n (X + 2) (by omega) le_rfl
  -- Define the 6 signal candidate pools
  set A_X := goodSet M X
  set A_T := goodSet M (X + 2)
  set P_XP := primePool X M I_sig A_X
  set P_X1 := semiPool X M I_sig A_X (34 / 100) (36 / 100)
  set P_X2 := semiPool X M I_sig A_X (38 / 100) (40 / 100)
  set P_TP := primePool (X + 2) M I_sig A_T
  set P_T1 := semiPool (X + 2) M I_sig A_T (42 / 100) (44 / 100)
  set P_T2 := semiPool (X + 2) M I_sig A_T (46 / 100) (48 / 100)
  have hIsig_sub : I_sig ⊆ Finset.Ico L_int R_int := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    rw [Finset.mem_Ico]
    have hhi_ge : 3 * X / 4 ≤ R_int := by
      have h1 : (3 * X / 4 : ℕ) ≤ ⌊hi⌋₊ := Nat.le_floor (by
        have h34 : ((3 * X / 4 : ℕ) : ℝ) ≤ 3 * (X : ℝ) / 4 := by
          have := Nat.div_mul_le_self (3 * X) 4
          have hcast : ((3 * X / 4 : ℕ) : ℝ) * 4 ≤ 3 * (X : ℝ) := by exact_mod_cast this
          linarith
        dsimp [hi]; linarith [Nat.cast_nonneg (α := ℝ) H])
      omega
    omega
  -- Lower bounds on all 6 candidate pools (all ≥ 3 / 32000 * X / (L * D))
  have hXP_lb : (3 / 32000 : ℝ) * (X : ℝ) / (L * (D : ℝ)) ≤ (P_XP.card : ℝ) := by
    have h1 := primePool_lower hD5 hX_even le_rfl (by omega) hX_ge_200 rfl rfl hL_pos
      hcX.1 hcX.2.2.2.2.2.2.2.2.1 hc_sw hC_sw hsw hcX.2.2.2.2.2.2.2.2.2.2.1
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have h2 : (3 / 32000 : ℝ) * (X : ℝ) / (L * (D : ℝ)) ≤ (3 / (80 * (D : ℝ))) * (X : ℝ) / L := by
      rw [show (3 / (80 * (D : ℝ))) * (X : ℝ) / L = (3 / 80 : ℝ) * ((X : ℝ) / (L * (D : ℝ))) by
          field_simp [hL_pos.ne', hDpos.ne'],
        show (3 / 32000 : ℝ) * (X : ℝ) / (L * (D : ℝ)) = (3 / 32000 : ℝ) * ((X : ℝ) / (L * (D : ℝ))) by ring]
      nlinarith [show (0 : ℝ) ≤ (X : ℝ) / (L * (D : ℝ)) by positivity]
    exact h2.trans h1
  have hTP_lb : (3 / 32000 : ℝ) * (X : ℝ) / (L * (D : ℝ)) ≤ (P_TP.card : ℝ) := by
    have h1 := primePool_lower hD5 hX2_even (by omega) le_rfl hX_ge_200 rfl rfl hL_pos
      hcT.1 hcT.2.2.2.2.2.2.2.2.1 hc_sw hC_sw hsw hcT.2.2.2.2.2.2.2.2.2.2.1
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have h2 : (3 / 32000 : ℝ) * (X : ℝ) / (L * (D : ℝ)) ≤ (3 / (80 * (D : ℝ))) * (X : ℝ) / L := by
      rw [show (3 / (80 * (D : ℝ))) * (X : ℝ) / L = (3 / 80 : ℝ) * ((X : ℝ) / (L * (D : ℝ))) by
          field_simp [hL_pos.ne', hDpos.ne'],
        show (3 / 32000 : ℝ) * (X : ℝ) / (L * (D : ℝ)) = (3 / 32000 : ℝ) * ((X : ℝ) / (L * (D : ℝ))) by ring]
      nlinarith [show (0 : ℝ) ≤ (X : ℝ) / (L * (D : ℝ)) by positivity]
    exact h2.trans h1
  -- Unified helper for the 4 semiprime bands (all have width β - α = 2/100 and 34/100 ≤ α < β ≤ 48/100)
  have hsemi_both : ∀ (n : ℕ) (hXn : X ≤ n) (hn2 : n ≤ X + 2) (h2n : 2 ∣ n)
      (α β : ℝ) (hα : 34 / 100 ≤ α) (hβ : β ≤ 48 / 100) (hw : β - α = 2 / 100),
      (3 / 32000 : ℝ) * (X : ℝ) / (L * (D : ℝ)) ≤
        ((semiPool n M I_sig (goodSet M n) α β).card : ℝ) ∧
      (∀ j < N, ∀ a < M,
        ((semiPool n M I_sig (goodSet M n) α β ∩ Finset.Ico (pt j) (pt (j + 1))).filter
          (fun q => q % M = a)).card ≤ 200000 * cap j) := by
    intro n hXn hn2 h2n α β hα hβ hw
    have hc := hcommon_n n hXn hn2
    have hn4 : 4 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hαβ : α < β := by linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hnα_ge : (n : ℝ) ^ (34 / 100 : ℝ) ≤ (n : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le hn1 hα
    have hnβ_le : (n : ℝ) ^ β ≤ (n : ℝ) ^ (48 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 hβ
    have hD_lt : (D : ℝ) < (n : ℝ) ^ α := by
      have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
      linarith [hc.2.2.1]
    have hqdiv_ge : ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ) ≤
        ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ β :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hnβ_le
    have hSband_ge : (β - α) / 8 ≤
        ∑ p ∈ (Finset.Icc 2 n).filter
          (fun p : ℕ => p.Prime ∧ α * Real.log n < Real.log p ∧ Real.log p ≤ β * Real.log n),
          (1 / (p : ℝ)) := by
      refine sum_inv_primes_band_ge hn4 (by linarith) hαβ (by linarith) hc_sw hsw
        (hc.2.2.2.2.1.trans hnα_ge) (by rw [hw]; exact hc.2.2.2.2.2.2.2.2.2.2.2.2.1) ?_
      have hrt : Real.sqrt ((34 / 100 : ℝ) * Real.log n) ≤ Real.sqrt (α * Real.log n) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hα (by linarith [hc.2.1]))
      have hexp1 : Real.exp (-c_sw * Real.sqrt (α * Real.log n)) ≤
          Real.exp (-c_sw * Real.sqrt ((34 / 100 : ℝ) * Real.log n)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hrt (by linarith only [hc_sw]))
      exact (mul_le_mul_of_nonneg_left hexp1 (by positivity)).trans hc.2.2.2.2.2.2.2.2.2.2.2.1
    have hSband_le : ∑ p ∈ (Finset.Icc 2 n).filter
          (fun p : ℕ => p.Prime ∧ α * Real.log n < Real.log p ∧ Real.log p ≤ β * Real.log n),
          (1 / (p : ℝ)) ≤ 25 :=
      sum_inv_primes_band_le hn4 hα hαβ (by linarith) (hc.2.2.2.2.1.trans hnα_ge) (by linarith [hc.2.1])
    constructor
    · have hlb := semiPool_lower hD5 h2n hXn hn2 hX_ge_200 rfl rfl hα hαβ hβ hL_pos hc.1 hD_lt
        (hc.2.2.2.2.2.1.trans_le hqdiv_ge) (hc.2.2.2.2.2.2.1.trans hqdiv_ge)
        (hc.2.2.2.2.2.2.2.1.trans (Real.rpow_le_rpow (Real.log_nonneg (by linarith [hc.2.2.2.2.2.2.1]))
          (Real.log_le_log (by linarith [hc.2.2.2.2.2.2.1]) hqdiv_ge) (by norm_num)))
        hc_sw hC_sw hsw
        (le_trans (by
          have hrt := Real.sqrt_le_sqrt (Real.log_le_log (by linarith [hc.2.2.2.2.2.2.1]) hqdiv_ge)
          have hexp1 : Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ β))) ≤
              Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ)))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hrt (by linarith only [hc_sw]))
          gcongr) hc.2.2.2.2.2.2.2.2.2.1)
        hSband_ge
      rw [hw] at hlb
      simpa only [show 3 * (2 / 100 : ℝ) / 640 = 3 / 32000 by norm_num] using hlb
    · intro j hj a ha
      have hstep := blkPt_step_bounds hW_pos hj
      have hvn : pt (j + 1) ≤ n := ((hpt_le_R j hj).trans hR_int_lt_X.le).trans hXn
      have hbt_arg : Real.exp (1 / 100 * L) ≤ (W : ℝ) / ((n : ℝ) ^ β * (M : ℝ)) :=
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
          (div_le_div_of_nonneg_left (Nat.cast_nonneg W) (by positivity)
            (mul_le_mul_of_nonneg_right hnβ_le (Nat.cast_nonneg M)))
      have hub := semiPool_block_upper (I_sig := I_sig) (A_good := goodSet M n)
        hn4 hL_pos hW_pos hstep.1 hstep.2 hvn ha hα hαβ hβ
        hD_lt hbt_arg hSband_le
      exact_mod_cast (hub.trans (hcap_lb j hj))
  have hX1_b := hsemi_both X le_rfl (by omega) hX_even (34 / 100) (36 / 100) (by norm_num) (by norm_num) (by norm_num)
  have hX2_b := hsemi_both X le_rfl (by omega) hX_even (38 / 100) (40 / 100) (by norm_num) (by norm_num) (by norm_num)
  have hT1_b := hsemi_both (X + 2) (by omega) le_rfl hX2_even (42 / 100) (44 / 100) (by norm_num) (by norm_num) (by norm_num)
  have hT2_b := hsemi_both (X + 2) (by omega) le_rfl hX2_even (46 / 100) (48 / 100) (by norm_num) (by norm_num) (by norm_num)
  have hXP_ub : ∀ j < N, ∀ a < M,
      ((P_XP ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a)).card ≤ 200000 * cap j := by
    intro j hj a ha
    have hstep := blkPt_step_bounds hW_pos hj
    have hvn : pt (j + 1) ≤ X := (hpt_le_R j hj).trans hR_int_lt_X.le
    exact_mod_cast ((primePool_block_upper hL_pos hW_pos hstep.1 hstep.2 hvn ha
      hcX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans (hcap_lb j hj))
  have hTP_ub : ∀ j < N, ∀ a < M,
      ((P_TP ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a)).card ≤ 200000 * cap j := by
    intro j hj a ha
    have hstep := blkPt_step_bounds hW_pos hj
    have hvn : pt (j + 1) ≤ X + 2 := ((hpt_le_R j hj).trans hR_int_lt_X.le).trans (by omega)
    exact_mod_cast ((primePool_block_upper hL_pos hW_pos hstep.1 hstep.2 hvn ha
      hcT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans (hcap_lb j hj))
  -- Cap all 6 pools at cap j per (Blk j, a)
  obtain ⟨C_XP, hCXP_sub, hCXP_cap, hCXP_card⟩ :=
    exists_capped_pool hW_pos hW_le_RL hMpos (by omega : 1 ≤ 200000)
      ((Finset.filter_subset _ _).trans hIsig_sub) hXP_ub
  obtain ⟨C_X1, hCX1_sub, hCX1_cap, hCX1_card⟩ :=
    exists_capped_pool hW_pos hW_le_RL hMpos (by omega : 1 ≤ 200000)
      ((Finset.filter_subset _ _).trans hIsig_sub) hX1_b.2
  obtain ⟨C_X2, hCX2_sub, hCX2_cap, hCX2_card⟩ :=
    exists_capped_pool hW_pos hW_le_RL hMpos (by omega : 1 ≤ 200000)
      ((Finset.filter_subset _ _).trans hIsig_sub) hX2_b.2
  obtain ⟨C_TP, hCTP_sub, hCTP_cap, hCTP_card⟩ :=
    exists_capped_pool hW_pos hW_le_RL hMpos (by omega : 1 ≤ 200000)
      ((Finset.filter_subset _ _).trans hIsig_sub) hTP_ub
  obtain ⟨C_T1, hCT1_sub, hCT1_cap, hCT1_card⟩ :=
    exists_capped_pool hW_pos hW_le_RL hMpos (by omega : 1 ≤ 200000)
      ((Finset.filter_subset _ _).trans hIsig_sub) hT1_b.2
  obtain ⟨C_T2, hCT2_sub, hCT2_cap, hCT2_card⟩ :=
    exists_capped_pool hW_pos hW_le_RL hMpos (by omega : 1 ≤ 200000)
      ((Finset.filter_subset _ _).trans hIsig_sub) hT2_b.2
  -- Set common parameter m and trim the 6 pools to exact sizes 2m, m, 2m, 2m, m, 2m
  let m : ℕ := min (min (C_XP.card / 2) (min C_X1.card (C_X2.card / 2)))
                   (min (C_TP.card / 2) (min C_T1.card (C_T2.card / 2)))
  have hm_ge : (1 / (10 : ℝ) ^ (10 : ℕ)) * scale X ≤ 5 * (m : ℝ) := by
    have hpool_ge : ∀ P C : Finset ℕ,
        (3 / 32000 : ℝ) * (X : ℝ) / (L * (D : ℝ)) ≤ (P.card : ℝ) →
        P.card ≤ 200000 * C.card →
        (4 / (10 : ℝ) ^ (10 : ℕ)) * scale X ≤ (C.card : ℝ) := by
      intro P C hPlb hPC
      have hPC_R : (P.card : ℝ) ≤ 200000 * (C.card : ℝ) := by exact_mod_cast hPC
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      have hsc_le : scale X ≤ (X : ℝ) / (L * (D : ℝ)) := by
        dsimp only [scale]
        rw [sq]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg X) (by positivity)
          (mul_le_mul_of_nonneg_left hD_le_L hL_pos.le)
      have h1 : (3 / (32000 * 200000) : ℝ) * scale X ≤ (C.card : ℝ) := by
        have h2 := hPlb.trans hPC_R
        have h3 : (3 / 32000 : ℝ) * scale X ≤ (3 / 32000 : ℝ) * (X : ℝ) / (L * (D : ℝ)) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hsc_le (by norm_num)
        have h4 : (3 / 32000 : ℝ) * scale X ≤ 200000 * (C.card : ℝ) := h3.trans h2
        have h5 : (3 / (32000 * 200000) : ℝ) * scale X = ((3 / 32000 : ℝ) * scale X) / 200000 := by ring
        rw [h5, div_le_iff₀ (by norm_num : (0 : ℝ) < 200000)]
        linarith only [h4]
      have h3 : (4 / (10 : ℝ) ^ (10 : ℕ)) ≤ 3 / (32000 * 200000 : ℝ) := by norm_num
      have hsc_nn : 0 ≤ scale X := by dsimp only [scale]; positivity
      exact (mul_le_mul_of_nonneg_right h3 hsc_nn).trans h1
    have h1 := hpool_ge P_XP C_XP hXP_lb hCXP_card
    have h2 := hpool_ge P_X1 C_X1 hX1_b.1 hCX1_card
    have h3 := hpool_ge P_X2 C_X2 hX2_b.1 hCX2_card
    have h4 := hpool_ge P_TP C_TP hTP_lb hCTP_card
    have h5 := hpool_ge P_T1 C_T1 hT1_b.1 hCT1_card
    have h6 := hpool_ge P_T2 C_T2 hT2_b.1 hCT2_card
    have hdiv2 : ∀ n : ℕ, (4 / (10 : ℝ) ^ (10 : ℕ)) * scale X ≤ (n : ℝ) →
        (1 / (10 : ℝ) ^ (10 : ℕ)) * scale X ≤ 5 * ((n / 2 : ℕ) : ℝ) := by
      intro n hn
      have hdiv := Nat.div_add_mod n 2
      have hmod := Nat.mod_lt n (by norm_num : 0 < 2)
      have hcast : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
      have hmodR : ((n % 2 : ℕ) : ℝ) < 2 := by exact_mod_cast hmod
      have hsc_big : (10 : ℝ) ^ (11 : ℕ) ≤ scale X := by
        dsimp only [scale]
        rw [le_div_iff₀ (pow_pos hL_pos 2), hX_eq_sq]
        have h1 : (10 : ℝ) ^ (11 : ℕ) * L ^ 2 ≤ Real.sqrt X := by
          have := hL_pow_le 2 (by omega)
          linarith only [hXhalf_ge, this, hL12_ge1]
        have hsq1 : (1 : ℝ) ≤ Real.sqrt X := by linarith only [hXhalf_ge, hL12_ge1]
        exact h1.trans (le_mul_of_one_le_right hsqrt_pos.le hsq1)
      linarith only [hn, hcast, hmodR, hsc_big]
    have hm_cases : m = C_XP.card / 2 ∨ m = C_X1.card ∨ m = C_X2.card / 2 ∨
        m = C_TP.card / 2 ∨ m = C_T1.card ∨ m = C_T2.card / 2 := by
      dsimp only [m]
      rcases min_cases (min (C_XP.card / 2) (min C_X1.card (C_X2.card / 2)))
          (min (C_TP.card / 2) (min C_T1.card (C_T2.card / 2))) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · rcases min_cases (C_XP.card / 2) (min C_X1.card (C_X2.card / 2)) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h']
        · exact Or.inl rfl
        · rcases min_cases C_X1.card (C_X2.card / 2) with ⟨h'', _⟩ | ⟨h'', _⟩ <;> rw [h'']
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases min_cases (C_TP.card / 2) (min C_T1.card (C_T2.card / 2)) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h']
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · rcases min_cases C_T1.card (C_T2.card / 2) with ⟨h'', _⟩ | ⟨h'', _⟩ <;> rw [h'']
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    rcases hm_cases with h | h | h | h | h | h <;> rw [h]
    · exact hdiv2 C_XP.card h1
    · linarith
    · exact hdiv2 C_X2.card h3
    · exact hdiv2 C_TP.card h4
    · linarith
    · exact hdiv2 C_T2.card h6
  obtain ⟨S_P, hSP_sub, hSP_card⟩ := Finset.exists_subset_card_eq (show 2 * m ≤ C_XP.card by
    have : m ≤ C_XP.card / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    omega)
  obtain ⟨S_1, hS1_sub, hS1_card⟩ := Finset.exists_subset_card_eq (show m ≤ C_X1.card by
    exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  obtain ⟨S_2, hS2_sub, hS2_card⟩ := Finset.exists_subset_card_eq (show 2 * m ≤ C_X2.card by
    have : m ≤ C_X2.card / 2 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    omega)
  obtain ⟨T_P, hTP_sub, hTP_card⟩ := Finset.exists_subset_card_eq (show 2 * m ≤ C_TP.card by
    have : m ≤ C_TP.card / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    omega)
  obtain ⟨T_1, hT1_sub, hT1_card⟩ := Finset.exists_subset_card_eq (show m ≤ C_T1.card by
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  obtain ⟨T_2, hT2_sub, hT2_card⟩ := Finset.exists_subset_card_eq (show 2 * m ≤ C_T2.card by
    have : m ≤ C_T2.card / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    omega)
  -- Membership & prime-factorization facts for the 6 trimmed sets
  have hSP_P : S_P ⊆ P_XP := hSP_sub.trans hCXP_sub
  have hS1_P : S_1 ⊆ P_X1 := hS1_sub.trans hCX1_sub
  have hS2_P : S_2 ⊆ P_X2 := hS2_sub.trans hCX2_sub
  have hTP_P : T_P ⊆ P_TP := hTP_sub.trans hCTP_sub
  have hT1_P : T_1 ⊆ P_T1 := hT1_sub.trans hCT1_sub
  have hT2_P : T_2 ⊆ P_T2 := hT2_sub.trans hCT2_sub
  have hmod3 := goodSet_mod_three (D := D) (X := X) (by omega) hX_mod3
  -- Pairwise disjointness among the 6 signal sets and B
  have hsemi_factors : ∀ (n : ℕ) (hXn : X ≤ n) (hn2 : n ≤ X + 2)
      (α β : ℝ) (hα : 34 / 100 ≤ α) (hβ : β ≤ 48 / 100) (q : ℕ),
      q ∈ semiPool n M I_sig (goodSet M n) α β →
      ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ n - q = p₁ * p₂ ∧
        α * Real.log n < Real.log p₁ ∧ Real.log p₁ ≤ β * Real.log n ∧
        (1 / 2 : ℝ) * Real.log n < Real.log p₂ ∧
        (4 * D : ℝ) < (p₁ : ℝ) ∧ (4 * D : ℝ) < (p₂ : ℝ) ∧ n < p₁ ^ 3 ∧ n < p₂ ^ 3 := by
    intro n hXn hn2 α β hα hβ q hq
    have hc := hcommon_n n hXn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    simp only [semiPool, Finset.mem_filter, I_sig, Finset.mem_Icc] at hq
    rcases hq.2.2 with ⟨p₁, p₂, hp1, hp2, hl1, hl1u, hprod⟩
    have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1.pos
    have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast hp2.pos
    have hp1_gt34 : (n : ℝ) ^ (34 / 100 : ℝ) < (p₁ : ℝ) := by
      have h1 : (n : ℝ) ^ (34 / 100 : ℝ) ≤ (n : ℝ) ^ α :=
        Real.rpow_le_rpow_of_exponent_le hn1 hα
      have h2 : (n : ℝ) ^ α < (p₁ : ℝ) := by
        rw [← Real.log_lt_log_iff (by positivity) hp1_pos, Real.log_rpow hn_pos]; exact hl1
      exact lt_of_le_of_lt h1 h2
    have hp1_le48 : (p₁ : ℝ) ≤ (n : ℝ) ^ (48 / 100 : ℝ) := by
      have h1 : (p₁ : ℝ) ≤ (n : ℝ) ^ β := by
        rw [← Real.log_le_log_iff hp1_pos (by positivity), Real.log_rpow hn_pos]; exact hl1u
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hn1 hβ)
    have hp2_gt_sqrt : (n : ℝ) ^ (1 / 2 : ℝ) < (p₂ : ℝ) := by
      have hprod_ge : ((n - q_hi : ℕ) : ℝ) ≤ (p₁ : ℝ) * (p₂ : ℝ) := by
        have : n - q_hi ≤ p₁ * p₂ := by omega
        exact_mod_cast this
      have hdiv_le : ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ) ≤ (p₂ : ℝ) := by
        calc ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ)
            ≤ ((n - q_hi : ℕ) : ℝ) / (p₁ : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp1_pos hp1_le48
          _ ≤ (p₂ : ℝ) := (div_le_iff₀ hp1_pos).mpr (by linarith)
      exact lt_of_lt_of_le hc.2.2.2.2.2.1 hdiv_le
    have hlogp2 : (1 / 2 : ℝ) * Real.log n < Real.log p₂ := by
      rw [← Real.log_rpow hn_pos]
      exact Real.log_lt_log (by positivity) hp2_gt_sqrt
    have hp2_gt34 : (n : ℝ) ^ (34 / 100 : ℝ) < (p₂ : ℝ) :=
      lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) hp2_gt_sqrt
    have hn_lt_p1c : n < p₁ ^ 3 := by
      have h1 : ((n : ℝ) ^ (34 / 100 : ℝ)) ^ (3 : ℕ) < (p₁ : ℝ) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ hp1_gt34 (by positivity) (by norm_num)
      exact_mod_cast (lt_trans hc.2.2.2.1 h1)
    have hn_lt_p2c : n < p₂ ^ 3 := by
      have h1 : ((n : ℝ) ^ (34 / 100 : ℝ)) ^ (3 : ℕ) < (p₂ : ℝ) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ hp2_gt34 (by positivity) (by norm_num)
      exact_mod_cast (lt_trans hc.2.2.2.1 h1)
    exact ⟨p₁, p₂, hp1, hp2, hprod, hl1, hl1u, hlogp2,
      hc.2.2.1.trans hp1_gt34, hc.2.2.1.trans hp2_gt34, hn_lt_p1c, hn_lt_p2c⟩
  -- Disjointness within X-pools and within T-pools
  have hd_SP_S1 : Disjoint S_P S_1 := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hpr := (Finset.mem_filter.mp (hSP_P h1)).2.2
    rcases hsemi_factors X le_rfl (by omega) (34 / 100) (36 / 100) (by norm_num) (by norm_num) q (hS1_P h2) with
      ⟨p₁, p₂, hp1, hp2, hprod, _⟩
    rw [hprod] at hpr
    exact Nat.not_prime_mul hp1.ne_one hp2.ne_one hpr
  have hd_SP_S2 : Disjoint S_P S_2 := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hpr := (Finset.mem_filter.mp (hSP_P h1)).2.2
    rcases hsemi_factors X le_rfl (by omega) (38 / 100) (40 / 100) (by norm_num) (by norm_num) q (hS2_P h2) with
      ⟨p₁, p₂, hp1, hp2, hprod, _⟩
    rw [hprod] at hpr
    exact Nat.not_prime_mul hp1.ne_one hp2.ne_one hpr
  have hd_S1_S2 : Disjoint S_1 S_2 := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    rcases hsemi_factors X le_rfl (by omega) (34 / 100) (36 / 100) (by norm_num) (by norm_num) q (hS1_P h1) with
      ⟨p₁, p₂, hp1, hp2, hprod1, _, hl1u, hl2, _⟩
    rcases hsemi_factors X le_rfl (by omega) (38 / 100) (40 / 100) (by norm_num) (by norm_num) q (hS2_P h2) with
      ⟨r₁, r₂, hr1, hr2, hprod2, hr1l, _, hr2l, _⟩
    have hdvd : p₁ ∣ r₁ * r₂ := ⟨p₂, hprod2.symm.trans hprod1⟩
    rcases hp1.dvd_mul.mp hdvd with hd1 | hd2
    · rw [(Nat.prime_dvd_prime_iff_eq hp1 hr1).mp hd1] at hl1u
      linarith
    · rw [(Nat.prime_dvd_prime_iff_eq hp1 hr2).mp hd2] at hl1u
      linarith
  have hd_TP_T1 : Disjoint T_P T_1 := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hpr := (Finset.mem_filter.mp (hTP_P h1)).2.2
    rcases hsemi_factors (X + 2) (by omega) le_rfl (42 / 100) (44 / 100) (by norm_num) (by norm_num) q (hT1_P h2) with
      ⟨p₁, p₂, hp1, hp2, hprod, _⟩
    rw [hprod] at hpr
    exact Nat.not_prime_mul hp1.ne_one hp2.ne_one hpr
  have hd_TP_T2 : Disjoint T_P T_2 := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hpr := (Finset.mem_filter.mp (hTP_P h1)).2.2
    rcases hsemi_factors (X + 2) (by omega) le_rfl (46 / 100) (48 / 100) (by norm_num) (by norm_num) q (hT2_P h2) with
      ⟨p₁, p₂, hp1, hp2, hprod, _⟩
    rw [hprod] at hpr
    exact Nat.not_prime_mul hp1.ne_one hp2.ne_one hpr
  have hd_T1_T2 : Disjoint T_1 T_2 := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    rcases hsemi_factors (X + 2) (by omega) le_rfl (42 / 100) (44 / 100) (by norm_num) (by norm_num) q (hT1_P h1) with
      ⟨p₁, p₂, hp1, hp2, hprod1, _, hl1u, hl2, _⟩
    rcases hsemi_factors (X + 2) (by omega) le_rfl (46 / 100) (48 / 100) (by norm_num) (by norm_num) q (hT2_P h2) with
      ⟨r₁, r₂, hr1, hr2, hprod2, hr1l, _, hr2l, _⟩
    have hdvd : p₁ ∣ r₁ * r₂ := ⟨p₂, hprod2.symm.trans hprod1⟩
    rcases hp1.dvd_mul.mp hdvd with hd1 | hd2
    · rw [(Nat.prime_dvd_prime_iff_eq hp1 hr1).mp hd1] at hl1u
      linarith [hcT.2.1]
    · rw [(Nat.prime_dvd_prime_iff_eq hp1 hr2).mp hd2] at hl1u
      linarith [hcT.2.1]
  -- Signal union Sig := Sig_X ∪ Sig_T
  set Sig_X := S_P ∪ S_1 ∪ S_2
  set Sig_T := T_P ∪ T_1 ∪ T_2
  set Sig := Sig_X ∪ Sig_T
  have hSigX_AX : ∀ q ∈ Sig_X, q % M ∈ A_X := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1 | h2
    · rcases Finset.mem_union.mp h1 with hP | h1'
      · exact (Finset.mem_filter.mp (hSP_P hP)).2.1
      · exact (Finset.mem_filter.mp (hS1_P h1')).2.1
    · exact (Finset.mem_filter.mp (hS2_P h2)).2.1
  have hSigT_AT : ∀ q ∈ Sig_T, q % M ∈ A_T := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1 | h2
    · rcases Finset.mem_union.mp h1 with hP | h1'
      · exact (Finset.mem_filter.mp (hTP_P hP)).2.1
      · exact (Finset.mem_filter.mp (hT1_P h1')).2.1
    · exact (Finset.mem_filter.mp (hT2_P h2)).2.1
  have hSig_sub_Isig : Sig ⊆ I_sig := by
    intro q hq
    rcases Finset.mem_union.mp hq with hX | hT
    · rcases Finset.mem_union.mp hX with h1 | h2
      · rcases Finset.mem_union.mp h1 with hP | h1'
        · exact (Finset.mem_filter.mp (hSP_P hP)).1
        · exact (Finset.mem_filter.mp (hS1_P h1')).1
      · exact (Finset.mem_filter.mp (hS2_P h2)).1
    · rcases Finset.mem_union.mp hT with h1 | h2
      · rcases Finset.mem_union.mp h1 with hP | h1'
        · exact (Finset.mem_filter.mp (hTP_P hP)).1
        · exact (Finset.mem_filter.mp (hT1_P h1')).1
      · exact (Finset.mem_filter.mp (hT2_P h2)).1
  have hSig_disj_B : Disjoint Sig B := by
    rw [Finset.disjoint_left]
    intro q hqS hqB
    simp only [B, Finset.mem_filter] at hqB
    rcases Finset.mem_union.mp hqS with hX | hT
    · rcases Finset.mem_union.mp hX with h1 | h2
      · rcases Finset.mem_union.mp h1 with hP | h1'
        · have hmem := Finset.mem_filter.mp (hSP_P hP)
          have hpeq := (Nat.prime_dvd_prime_iff_eq hp0_pr hmem.2.2).mp hqB.2.2.1
          have hqle : q ≤ q_hi := (Finset.mem_Icc.mp hmem.1).2
          have h1 : (X - q_hi : ℕ) ≤ p₀ := by omega
          have h2 : (4 * D : ℝ) < ((X - q_hi : ℕ) : ℝ) := by
            have h34 : (X : ℝ) ^ (34 / 100 : ℝ) < ((X - q_hi : ℕ) : ℝ) := by
              have h1' : (X : ℝ) ^ (34 / 100 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
              have h2' : Real.log ((X : ℝ) ^ (1 / 2 : ℝ)) < Real.log ((X - q_hi : ℕ) : ℝ) := by
                rw [Real.log_rpow hX_posR]; exact hcX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              exact lt_of_le_of_lt h1' ((Real.log_lt_log_iff (by positivity)
                (by exact_mod_cast (by omega : 0 < X - q_hi))).mp h2')
            linarith [hcX.2.2.1]
          have hp0R : (p₀ : ℝ) ≤ 4 * (D : ℝ) := by exact_mod_cast (show p₀ ≤ 4 * D by omega)
          have h1R : ((X - q_hi : ℕ) : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast h1
          linarith
        · rcases hsemi_factors X le_rfl (by omega) (34 / 100) (36 / 100) (by norm_num) (by norm_num) q (hS1_P h1') with
            ⟨r₁, r₂, hr1, hr2, hprod, _, _, _, hr1_gt, hr2_gt, _⟩
          rw [hprod] at hqB
          rcases hp0_pr.dvd_mul.mp hqB.2.2.1 with hd1 | hd2
          · have heq := (Nat.prime_dvd_prime_iff_eq hp0_pr hr1).mp hd1
            have : (p₀ : ℝ) ≤ 4 * (D : ℝ) := by exact_mod_cast (show p₀ ≤ 4 * D by omega)
            rw [← heq] at hr1_gt; linarith
          · have heq := (Nat.prime_dvd_prime_iff_eq hp0_pr hr2).mp hd2
            have : (p₀ : ℝ) ≤ 4 * (D : ℝ) := by exact_mod_cast (show p₀ ≤ 4 * D by omega)
            rw [← heq] at hr2_gt; linarith
      · rcases hsemi_factors X le_rfl (by omega) (38 / 100) (40 / 100) (by norm_num) (by norm_num) q (hS2_P h2) with
          ⟨r₁, r₂, hr1, hr2, hprod, _, _, _, hr1_gt, hr2_gt, _⟩
        rw [hprod] at hqB
        rcases hp0_pr.dvd_mul.mp hqB.2.2.1 with hd1 | hd2
        · have heq := (Nat.prime_dvd_prime_iff_eq hp0_pr hr1).mp hd1
          have : (p₀ : ℝ) ≤ 4 * (D : ℝ) := by exact_mod_cast (show p₀ ≤ 4 * D by omega)
          rw [← heq] at hr1_gt; linarith
        · have heq := (Nat.prime_dvd_prime_iff_eq hp0_pr hr2).mp hd2
          have : (p₀ : ℝ) ≤ 4 * (D : ℝ) := by exact_mod_cast (show p₀ ≤ 4 * D by omega)
          rw [← heq] at hr2_gt; linarith
    · rcases Finset.mem_union.mp hT with h1 | h2
      · rcases Finset.mem_union.mp h1 with hP | h1'
        · have hmem := Finset.mem_filter.mp (hTP_P hP)
          have hpeq := (Nat.prime_dvd_prime_iff_eq hp1_pr hmem.2.2).mp hqB.2.2.2
          have hqle : q ≤ q_hi := (Finset.mem_Icc.mp hmem.1).2
          have h1 : (X + 2 - q_hi : ℕ) ≤ p₁ := by omega
          have h2 : (4 * D : ℝ) < ((X + 2 - q_hi : ℕ) : ℝ) := by
            have h34 : ((X + 2 : ℕ) : ℝ) ^ (34 / 100 : ℝ) < ((X + 2 - q_hi : ℕ) : ℝ) := by
              have h1' : ((X + 2 : ℕ) : ℝ) ^ (34 / 100 : ℝ) ≤ ((X + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X + 2)) (by norm_num)
              have h2' : Real.log (((X + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) < Real.log ((X + 2 - q_hi : ℕ) : ℝ) := by
                rw [Real.log_rpow (by positivity)]; exact hcT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              exact lt_of_le_of_lt h1' ((Real.log_lt_log_iff (by positivity)
                (by exact_mod_cast (by omega : 0 < X + 2 - q_hi))).mp h2')
            linarith [hcT.2.2.1]
          have hp1R : (p₁ : ℝ) ≤ 4 * (D : ℝ) := by exact_mod_cast (show p₁ ≤ 4 * D by omega)
          have h1R : ((X + 2 - q_hi : ℕ) : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast h1
          linarith
        · rcases hsemi_factors (X + 2) (by omega) le_rfl (42 / 100) (44 / 100) (by norm_num) (by norm_num) q (hT1_P h1') with
            ⟨r₁, r₂, hr1, hr2, hprod, _, _, _, hr1_gt, hr2_gt, _⟩
          rw [hprod] at hqB
          rcases hp1_pr.dvd_mul.mp hqB.2.2.2 with hd1 | hd2
          · have heq := (Nat.prime_dvd_prime_iff_eq hp1_pr hr1).mp hd1
            have : (p₁ : ℝ) ≤ 4 * (D : ℝ) := by exact_mod_cast (show p₁ ≤ 4 * D by omega)
            rw [← heq] at hr1_gt; linarith
          · have heq := (Nat.prime_dvd_prime_iff_eq hp1_pr hr2).mp hd2
            have : (p₁ : ℝ) ≤ 4 * (D : ℝ) := by exact_mod_cast (show p₁ ≤ 4 * D by omega)
            rw [← heq] at hr2_gt; linarith
      · rcases hsemi_factors (X + 2) (by omega) le_rfl (46 / 100) (48 / 100) (by norm_num) (by norm_num) q (hT2_P h2) with
          ⟨r₁, r₂, hr1, hr2, hprod, _, _, _, hr1_gt, hr2_gt, _⟩
        rw [hprod] at hqB
        rcases hp1_pr.dvd_mul.mp hqB.2.2.2 with hd1 | hd2
        · have heq := (Nat.prime_dvd_prime_iff_eq hp1_pr hr1).mp hd1
          have : (p₁ : ℝ) ≤ 4 * (D : ℝ) := by exact_mod_cast (show p₁ ≤ 4 * D by omega)
          rw [← heq] at hr1_gt; linarith
        · have heq := (Nat.prime_dvd_prime_iff_eq hp1_pr hr2).mp hd2
          have : (p₁ : ℝ) ≤ 4 * (D : ℝ) := by exact_mod_cast (show p₁ ≤ 4 * D by omega)
          rw [← heq] at hr2_gt; linarith
  -- Per-cell size of Sig is ≤ target j
  have hSig_cell_le : ∀ j < N, ∀ a < M,
      ((Sig ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a)).card ≤ target j := by
    intro j hj a ha
    by_cases haX : a ∈ A_X
    · have haT : a ∉ A_T := Finset.disjoint_left.mp hmod3.2.2 haX
      have hsub : (Sig ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a) ⊆
          ((C_XP ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a)) ∪
          ((C_X1 ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a)) ∪
          ((C_X2 ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a)) := by
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_inter, Sig, Sig_X, Finset.mem_union] at hq ⊢
        rcases hq.1.1 with ((hqP | hq1) | hq2) | hqT
        · exact Or.inl (Or.inl ⟨⟨hSP_sub hqP, hq.1.2⟩, hq.2⟩)
        · exact Or.inl (Or.inr ⟨⟨hS1_sub hq1, hq.1.2⟩, hq.2⟩)
        · exact Or.inr ⟨⟨hS2_sub hq2, hq.1.2⟩, hq.2⟩
        · exact absurd (hq.2 ▸ hSigT_AT q hqT) haT
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ _ + _ + _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        _ ≤ cap j + cap j + cap j :=
            Nat.add_le_add (Nat.add_le_add (hCXP_cap j hj a ha) (hCX1_cap j hj a ha)) (hCX2_cap j hj a ha)
        _ ≤ target j := by dsimp [cap]; omega
    · by_cases haT : a ∈ A_T
      · have hsub : (Sig ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a) ⊆
            ((C_TP ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a)) ∪
            ((C_T1 ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a)) ∪
            ((C_T2 ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a)) := by
          intro q hq
          simp only [Finset.mem_filter, Finset.mem_inter, Sig, Sig_T, Finset.mem_union] at hq ⊢
          rcases hq.1.1 with hqX | ((hqP | hq1) | hq2)
          · exact absurd (hq.2 ▸ hSigX_AX q hqX) haX
          · exact Or.inl (Or.inl ⟨⟨hTP_sub hqP, hq.1.2⟩, hq.2⟩)
          · exact Or.inl (Or.inr ⟨⟨hT1_sub hq1, hq.1.2⟩, hq.2⟩)
          · exact Or.inr ⟨⟨hT2_sub hq2, hq.1.2⟩, hq.2⟩
        calc _ ≤ _ := Finset.card_le_card hsub
          _ ≤ _ + _ + _ := (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
          _ ≤ cap j + cap j + cap j :=
              Nat.add_le_add (Nat.add_le_add (hCTP_cap j hj a ha) (hCT1_cap j hj a ha)) (hCT2_cap j hj a ha)
          _ ≤ target j := by dsimp [cap]; omega
      · have hemp : (Sig ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro q hq
          simp only [Finset.mem_filter, Finset.mem_inter, Sig, Finset.mem_union] at hq
          rcases hq.1.1 with hqX | hqT
          · exact haX (hq.2 ▸ hSigX_AX q hqX)
          · exact haT (hq.2 ▸ hSigT_AT q hqT)
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _
  -- Top up each (Blk j, a) (with a.Coprime M) from background B to hit target j
  let copA : Finset ℕ := (Finset.range M).filter (fun a => a.Coprime M)
  let sigCell : ℕ × ℕ → Finset ℕ := fun ja =>
    (Sig ∩ Finset.Ico (pt ja.1) (pt (ja.1 + 1))).filter (fun q => q % M = ja.2)
  let bgCell : ℕ × ℕ → Finset ℕ := fun ja =>
    (B ∩ Finset.Ico (pt ja.1) (pt (ja.1 + 1))).filter (fun q => q % M = ja.2)
  have htop : ∀ ja : ℕ × ℕ,
      ∃ B' ⊆ bgCell ja,
        (ja.1 < N ∧ ja.2 ∈ copA → B'.card = target ja.1 - (sigCell ja).card) := by
    intro ja
    by_cases hcond : ja.1 < N ∧ ja.2 ∈ copA
    · have ha_mem := Finset.mem_filter.mp hcond.2
      have hge := hB_cell_ge ja.1 hcond.1 ja.2 ha_mem.1 ha_mem.2
      obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq
        (show target ja.1 - (sigCell ja).card ≤ (bgCell ja).card by dsimp only [bgCell]; omega)
      exact ⟨B', hB'sub, fun _ => hB'card⟩
    · exact ⟨∅, Finset.empty_subset _, fun h => absurd h hcond⟩
  choose bgPick hbgPick_sub hbgPick_card using htop
  let idxQ := Finset.range N ×ˢ copA
  let B_used := idxQ.biUnion bgPick
  let Q := Sig ∪ B_used
  have hBused_sub_B : B_used ⊆ B := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨ja, _, hq'⟩
    have hq_c := hbgPick_sub ja hq'
    simp only [bgCell, Finset.mem_filter, Finset.mem_inter] at hq_c
    exact hq_c.1.1
  have hQ_sub_Ico : Q ⊆ Finset.Ico L_int R_int := by
    intro q hq
    rcases Finset.mem_union.mp hq with hS | hB
    · exact hIsig_sub (hSig_sub_Isig hS)
    · exact (Finset.mem_filter.mp (hBused_sub_B hB)).1
  have hQ_cop : ∀ q ∈ Q, q.Coprime M := by
    intro q hq
    rcases Finset.mem_union.mp hq with hS | hB
    · rcases Finset.mem_union.mp hS with hX | hT
      · have h1 := (Finset.mem_filter.mp (hSigX_AX q hX)).2.1
        exact coprime_mod_left_iff.mp h1
      · have h1 := (Finset.mem_filter.mp (hSigT_AT q hT)).2.1
        exact coprime_mod_left_iff.mp h1
    · exact (Finset.mem_filter.mp (hBused_sub_B hB)).2.1
  have hQ_mem_J : Q ∈ J.powerset := by
    rw [Finset.mem_powerset]
    intro q hq
    have hqIco := Finset.mem_Ico.mp (hQ_sub_Ico hq)
    have hqCop := hQ_cop q hq
    have h2M : 2 ∣ M := dvd_lcmUpto_of_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hqOdd : Odd q := by
      rw [Nat.odd_iff]
      by_contra hev
      have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
      have hg : 2 ∣ Nat.gcd q M := Nat.dvd_gcd h2q h2M
      rw [hqCop.gcd_eq_one] at hg
      omega
    have hL_even : Even L_int := by
      have : L_int = 2 ^ (k - 1) := by
        dsimp [L_int, X]
        rw [show 2 ^ k = 2 * 2 ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
        exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [this]
      exact even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : k - 1 ≠ 0))
    have hq_ne_L : q ≠ L_int := by
      intro heq; subst heq
      exact (Nat.not_even_iff_odd.mpr hqOdd) hL_even
    have hq_gt_lo : lo < (q : ℝ) := by
      rw [← hlo_eq]; exact_mod_cast (by omega : L_int < q)
    have hq_le_hi : (q : ℝ) ≤ hi := by
      have h1 : q ≤ ⌊hi⌋₊ := by omega
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by dsimp [hi]; positivity))
    simp only [J, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hqOdd, hq_gt_lo, hq_le_hi⟩
  -- Exact cell cardinality of Q = target j
  have hQ_cell : ∀ j < N, ∀ a ∈ Finset.range M, a.Coprime M →
      ((Q ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a)).card = target j := by
    intro j hj a ha hcop_a
    have ha_copA : a ∈ copA := Finset.mem_filter.mpr ⟨ha, hcop_a⟩
    have hcell_eq : (Q ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a) =
        sigCell (j, a) ∪ bgPick (j, a) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union, Q, sigCell, B_used,
        Finset.mem_biUnion, idxQ, Finset.mem_product, Finset.mem_range]
      constructor
      · rintro ⟨⟨hS | ⟨⟨j', a'⟩, ⟨hj', ha'⟩, hqb⟩, hqB⟩, hqM⟩
        · exact Or.inl ⟨⟨hS, hqB⟩, hqM⟩
        · have hqc := hbgPick_sub (j', a') hqb
          simp only [bgCell, Finset.mem_filter, Finset.mem_inter] at hqc
          have hj_eq : j' = j := by
            by_contra hne
            have hbd := blk_pairwiseDisjoint hW_pos
              (Finset.mem_coe.mpr (Finset.mem_range.mpr hj'))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr hj)) hne
            exact Finset.disjoint_left.mp hbd hqc.1.2 hqB
          have ha_eq : a' = a := hqc.2.symm.trans hqM
          subst hj_eq; subst ha_eq
          exact Or.inr hqb
      · rintro (⟨⟨hS, hqB⟩, hqM⟩ | hqb)
        · exact ⟨⟨Or.inl hS, hqB⟩, hqM⟩
        · have hqc := hbgPick_sub (j, a) hqb
          simp only [bgCell, Finset.mem_filter, Finset.mem_inter] at hqc
          exact ⟨⟨Or.inr ⟨(j, a), ⟨hj, ha_copA⟩, hqb⟩, hqc.1.2⟩, hqc.2⟩
    have hdisj_cell : Disjoint (sigCell (j, a)) (bgPick (j, a)) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      have h1' := (Finset.mem_filter.mp h1).1
      have h2' := (Finset.mem_filter.mp (hbgPick_sub (j, a) h2)).1
      exact Finset.disjoint_left.mp hSig_disj_B (Finset.mem_inter.mp h1').1 (Finset.mem_inter.mp h2').1
    rw [hcell_eq, Finset.card_union_of_disjoint hdisj_cell, hbgPick_card (j, a) ⟨hj, ha_copA⟩]
    have hle := hSig_cell_le j hj a (Finset.mem_range.mp ha)
    dsimp only [sigCell] at *
    omega
  -- Verify equidistribution via Section 4
  have hequi := equidistribution_of_block_targets (X := X) (D := D) (L_int := L_int)
    (R_int := R_int) (W := W) (L := L) (lo := lo) (hi := hi) (Q := Q)
    (by omega) hW_pos hW_le_RL hlo_eq hlo_ge_2 hhi_lt_R hL_pos hlog_lo hQ_sub_Ico hQ_cop hQ_cell
    (by
      have h1 : 16 * (W : ℝ) / L ≤ (1 / 2 : ℝ) * Real.sqrt X * L ^ 2 := by
        calc 16 * (W : ℝ) / L ≤ 16 * ((1 / 32 : ℝ) * Real.sqrt X * L ^ 3) / L := by gcongr
          _ = (1 / 2 : ℝ) * Real.sqrt X * L ^ 2 := by field_simp [hL_pos.ne']; ring
      have h2 : 5 * (M : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt X * L ^ 2 := by
        have hL6 := hL_pow_le 6 (by omega)
        have h5M : 5 * (M : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt X := by
          linarith only [hM_le_L6, hL6, hXhalf_ge, hL12_ge1]
        exact h5M.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL_ge_1))
      linarith only [h1, h2])
  -- Identify keep X S = S_P ∪ S_1 ∪ S_2 and keep (X+2) T = T_P ∪ T_1 ∪ T_2
  have hp0_cube_le_X : p₀ ^ 3 ≤ X := by
    have h4D_le : (4 * D : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
      have h1' : (4 * D : ℝ) ≤ 200 * L ^ (12 : ℕ) := by
        have : L ≤ L ^ (12 : ℕ) := le_self_pow₀ hL_ge_1 (by norm_num)
        linarith only [hD_le_L, this, hL1000]
      exact h1'.trans (hX01_ge.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)))
    have hp0_le_13 : (p₀ : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) :=
      le_trans (by exact_mod_cast (show p₀ ≤ 4 * D by omega)) h4D_le
    have h3 := pow_le_pow_left₀ (Nat.cast_nonneg p₀) hp0_le_13 3
    have hX3 : ((X : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (X : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_posR.le]; norm_num
    rw [hX3] at h3
    exact_mod_cast h3
  have hp1_cube_le_X2 : p₁ ^ 3 ≤ X + 2 := by
    have h4D_le : (4 * D : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
      have h1' : (4 * D : ℝ) ≤ 200 * L ^ (12 : ℕ) := by
        have : L ≤ L ^ (12 : ℕ) := le_self_pow₀ hL_ge_1 (by norm_num)
        linarith only [hD_le_L, this, hL1000]
      exact h1'.trans (hX01_ge.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)))
    have hp1_le_13 : (p₁ : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) :=
      le_trans (by exact_mod_cast (show p₁ ≤ 4 * D by omega)) h4D_le
    have h3 := pow_le_pow_left₀ (Nat.cast_nonneg p₁) hp1_le_13 3
    have hX3 : ((X : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (X : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_posR.le]; norm_num
    rw [hX3] at h3
    have : p₁ ^ 3 ≤ X := by exact_mod_cast h3
    omega
  have hIsig_winX : ∀ q ∈ I_sig, q ∈ win X := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    simp only [win, Finset.mem_filter, Finset.mem_range]
    omega
  have hIsig_winT : ∀ q ∈ I_sig, q ∈ win (X + 2) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    simp only [win, Finset.mem_filter, Finset.mem_range]
    omega
  have hkeepX : keep X (Q ∩ win X) = Sig_X := by
    ext q
    simp only [keep, rough, Finset.mem_filter, Finset.mem_inter, Q, Sig, Finset.mem_union]
    constructor
    · rintro ⟨⟨(hqX | hqT) | hqB, _⟩, hrough⟩
      · exact hqX
      · exfalso
        have haT := hSigT_AT q hqT
        have hq3 : q % 3 = 2 := by
          have h3M : 3 ∣ M := dvd_lcmUpto_of_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          rw [← Nat.mod_mod_of_dvd q h3M]
          exact hmod3.2.1 (q % M) haT
        have hq_le_X : q ≤ X := by
          have := (Finset.mem_Icc.mp (hSig_sub_Isig (Finset.mem_union_right _ hqT))).2
          omega
        have h3dvd : 3 ∣ (X - q) :=
          (Nat.modEq_iff_dvd' hq_le_X).mp (by rw [Nat.ModEq, hq3, hX_mod3])
        exact hrough 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) Nat.prime_three (by omega) h3dvd
      · exfalso
        have hBmem := Finset.mem_filter.mp (hBused_sub_B hqB)
        exact hrough p₀ (Finset.mem_Icc.mpr ⟨hp0_pr.two_le, by
          have : p₀ ≤ p₀ ^ 3 := le_self_pow₀ hp0_pr.one_lt.le (by norm_num); omega⟩)
          hp0_pr hp0_cube_le_X hBmem.2.2.1
    · intro hqX
      have hqI : q ∈ I_sig := hSig_sub_Isig (Finset.mem_union_left _ hqX)
      refine ⟨⟨Or.inl (Or.inl hqX), hIsig_winX q hqI⟩, ?_⟩
      intro p _ hp_pr hp3 hdvd
      rcases Finset.mem_union.mp hqX with hP1 | h2
      · rcases Finset.mem_union.mp hP1 with hP | h1
        · have hmem := Finset.mem_filter.mp (hSP_P hP)
          have hpeq := (Nat.prime_dvd_prime_iff_eq hp_pr hmem.2.2).mp hdvd
          have hqle : q ≤ q_hi := (Finset.mem_Icc.mp hmem.1).2
          have hlt : X < (X - q_hi) ^ 3 := by
            have h1 : (1 / 2 : ℝ) * Real.log X < Real.log ((X - q_hi : ℕ) : ℝ) :=
              hcX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            have hL_eq : Real.log (X : ℝ) = L := rfl
            have h2 : Real.log (X : ℝ) < Real.log (((X - q_hi) ^ 3 : ℕ) : ℝ) := by
              conv_rhs => rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
              linarith only [h1, hL_pos, hL_eq]
            exact_mod_cast (Real.log_lt_log_iff hX_posR
              (by exact_mod_cast pow_pos (by omega : 0 < X - q_hi) 3)).mp h2
          have hle_c : (X - q_hi) ^ 3 ≤ (X - q) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          subst hpeq
          omega
        · rcases hsemi_factors X le_rfl (by omega) (34 / 100) (36 / 100) (by norm_num) (by norm_num) q (hS1_P h1) with
            ⟨r₁, r₂, hr1, hr2, hprod, _, _, _, _, _, hr1c, hr2c⟩
          rw [hprod] at hdvd
          rcases hp_pr.dvd_mul.mp hdvd with hd1 | hd2
          · rw [(Nat.prime_dvd_prime_iff_eq hp_pr hr1).mp hd1] at hp3; omega
          · rw [(Nat.prime_dvd_prime_iff_eq hp_pr hr2).mp hd2] at hp3; omega
      · rcases hsemi_factors X le_rfl (by omega) (38 / 100) (40 / 100) (by norm_num) (by norm_num) q (hS2_P h2) with
          ⟨r₁, r₂, hr1, hr2, hprod, _, _, _, _, _, hr1c, hr2c⟩
        rw [hprod] at hdvd
        rcases hp_pr.dvd_mul.mp hdvd with hd1 | hd2
        · rw [(Nat.prime_dvd_prime_iff_eq hp_pr hr1).mp hd1] at hp3; omega
        · rw [(Nat.prime_dvd_prime_iff_eq hp_pr hr2).mp hd2] at hp3; omega
  have hkeepT : keep (X + 2) (Q ∩ win (X + 2)) = Sig_T := by
    ext q
    simp only [keep, rough, Finset.mem_filter, Finset.mem_inter, Q, Sig, Finset.mem_union]
    constructor
    · rintro ⟨⟨(hqX | hqT) | hqB, _⟩, hrough⟩
      · exfalso
        have haX := hSigX_AX q hqX
        have hq3 : q % 3 = 1 := by
          have h3M : 3 ∣ M := dvd_lcmUpto_of_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          rw [← Nat.mod_mod_of_dvd q h3M]
          exact hmod3.1 (q % M) haX
        have hq_le : q ≤ X + 2 := by
          have := (Finset.mem_Icc.mp (hSig_sub_Isig (Finset.mem_union_left _ hqX))).2
          omega
        have h3dvd : 3 ∣ (X + 2 - q) :=
          (Nat.modEq_iff_dvd' hq_le).mp (by rw [Nat.ModEq, hq3]; omega)
        exact hrough 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) Nat.prime_three (by omega) h3dvd
      · exact hqT
      · exfalso
        have hBmem := Finset.mem_filter.mp (hBused_sub_B hqB)
        exact hrough p₁ (Finset.mem_Icc.mpr ⟨hp1_pr.two_le, by
          have : p₁ ≤ p₁ ^ 3 := le_self_pow₀ hp1_pr.one_lt.le (by norm_num); omega⟩)
          hp1_pr hp1_cube_le_X2 hBmem.2.2.2
    · intro hqT
      have hqI : q ∈ I_sig := hSig_sub_Isig (Finset.mem_union_right _ hqT)
      refine ⟨⟨Or.inl (Or.inr hqT), hIsig_winT q hqI⟩, ?_⟩
      intro p _ hp_pr hp3 hdvd
      rcases Finset.mem_union.mp hqT with hP1 | h2
      · rcases Finset.mem_union.mp hP1 with hP | h1
        · have hmem := Finset.mem_filter.mp (hTP_P hP)
          have hpeq := (Nat.prime_dvd_prime_iff_eq hp_pr hmem.2.2).mp hdvd
          have hqle : q ≤ q_hi := (Finset.mem_Icc.mp hmem.1).2
          have hlt : X + 2 < (X + 2 - q_hi) ^ 3 := by
            have h1 : (1 / 2 : ℝ) * Real.log ((X + 2 : ℕ) : ℝ) < Real.log ((X + 2 - q_hi : ℕ) : ℝ) :=
              hcT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            have h2 : Real.log ((X + 2 : ℕ) : ℝ) < Real.log (((X + 2 - q_hi) ^ 3 : ℕ) : ℝ) := by
              rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]; linarith only [h1, hlogX_le_X2, hL_pos]
            exact_mod_cast (Real.log_lt_log_iff (by positivity)
              (by exact_mod_cast pow_pos (by omega : 0 < X + 2 - q_hi) 3)).mp h2
          have hle_c : (X + 2 - q_hi) ^ 3 ≤ (X + 2 - q) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          subst hpeq
          omega
        · rcases hsemi_factors (X + 2) (by omega) le_rfl (42 / 100) (44 / 100) (by norm_num) (by norm_num) q (hT1_P h1) with
            ⟨r₁, r₂, hr1, hr2, hprod, _, _, _, _, _, hr1c, hr2c⟩
          rw [hprod] at hdvd
          rcases hp_pr.dvd_mul.mp hdvd with hd1 | hd2
          · rw [(Nat.prime_dvd_prime_iff_eq hp_pr hr1).mp hd1] at hp3; omega
          · rw [(Nat.prime_dvd_prime_iff_eq hp_pr hr2).mp hd2] at hp3; omega
      · rcases hsemi_factors (X + 2) (by omega) le_rfl (46 / 100) (48 / 100) (by norm_num) (by norm_num) q (hT2_P h2) with
          ⟨r₁, r₂, hr1, hr2, hprod, _, _, _, _, _, hr1c, hr2c⟩
        rw [hprod] at hdvd
        rcases hp_pr.dvd_mul.mp hdvd with hd1 | hd2
        · rw [(Nat.prime_dvd_prime_iff_eq hp_pr hr1).mp hd1] at hp3; omega
        · rw [(Nat.prime_dvd_prime_iff_eq hp_pr hr2).mp hd2] at hp3; omega
  -- Apply keep_and_score_of_decomp to X and X + 2
  have hscoreX := keep_and_score_of_decomp (n := X) (m := m) (S := Q ∩ win X)
    (S_P := S_P) (S_1 := S_1) (S_2 := S_2)
    (α₁ := 34 / 100) (β₁ := 36 / 100) (α₂ := 38 / 100) (β₂ := 40 / 100)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hkeepX hd_SP_S1 hd_SP_S2 hd_S1_S2 hSP_card hS1_card hS2_card
    (fun q hq => by
      have hmem := Finset.mem_filter.mp (hSP_P hq)
      have hqle : q ≤ q_hi := (Finset.mem_Icc.mp hmem.1).2
      refine ⟨hmem.2.2, hcX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans_le ?_⟩
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < X - q_hi))
        (by exact_mod_cast (by omega : X - q_hi ≤ X - q)))
    (fun q hq => by
      rcases hsemi_factors X le_rfl (by omega) (34 / 100) (36 / 100) (by norm_num) (by norm_num) q (hS1_P hq) with
        ⟨r₁, r₂, hr1, hr2, hprod, hl1, hl1u, hl2, _⟩
      exact ⟨r₁, r₂, hr1, hr2, hprod, hl1, hl1u, hl2⟩)
    (fun q hq => by
      rcases hsemi_factors X le_rfl (by omega) (38 / 100) (40 / 100) (by norm_num) (by norm_num) q (hS2_P hq) with
        ⟨r₁, r₂, hr1, hr2, hprod, hl1, hl1u, hl2, _⟩
      exact ⟨r₁, r₂, hr1, hr2, hprod, hl1, hl1u, hl2⟩)
  have hscoreT := keep_and_score_of_decomp (n := X + 2) (m := m) (S := Q ∩ win (X + 2))
    (S_P := T_P) (S_1 := T_1) (S_2 := T_2)
    (α₁ := 42 / 100) (β₁ := 44 / 100) (α₂ := 46 / 100) (β₂ := 48 / 100)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hkeepT hd_TP_T1 hd_TP_T2 hd_T1_T2 hTP_card hT1_card hT2_card
    (fun q hq => by
      have hmem := Finset.mem_filter.mp (hTP_P hq)
      have hqle : q ≤ q_hi := (Finset.mem_Icc.mp hmem.1).2
      refine ⟨hmem.2.2, hcT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans_le ?_⟩
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < X + 2 - q_hi))
        (by exact_mod_cast (by omega : X + 2 - q_hi ≤ X + 2 - q)))
    (fun q hq => by
      rcases hsemi_factors (X + 2) (by omega) le_rfl (42 / 100) (44 / 100) (by norm_num) (by norm_num) q (hT1_P hq) with
        ⟨r₁, r₂, hr1, hr2, hprod, hl1, hl1u, hl2, _⟩
      exact ⟨r₁, r₂, hr1, hr2, hprod, hl1, hl1u, hl2⟩)
    (fun q hq => by
      rcases hsemi_factors (X + 2) (by omega) le_rfl (46 / 100) (48 / 100) (by norm_num) (by norm_num) q (hT2_P hq) with
        ⟨r₁, r₂, hr1, hr2, hprod, hl1, hl1u, hl2, _⟩
      exact ⟨r₁, r₂, hr1, hr2, hprod, hl1, hl1u, hl2⟩)
  have hrX : r X (Q ∩ win X) = 5 * (m : ℝ) := hscoreX.1
  have hdX : d X (Q ∩ win X) = 3 * (m : ℝ) := hscoreX.2.1
  have hscX_mid : ∀ s ∈ Set.Icc (1 / 3 : ℝ) (1 / 2), 36 / 100 ≤ s → s ≤ 38 / 100 →
      score X (Q ∩ win X) s = (m : ℝ) := hscoreX.2.2.2.1
  have hscX_hi : ∀ s ∈ Set.Icc (1 / 3 : ℝ) (1 / 2), 40 / 100 ≤ s →
      score X (Q ∩ win X) s ≤ -(7 * (m : ℝ)) := hscoreX.2.2.2.2
  have hrT : r (X + 2) (Q ∩ win (X + 2)) = 5 * (m : ℝ) := hscoreT.1
  have hdT : d (X + 2) (Q ∩ win (X + 2)) = 3 * (m : ℝ) := hscoreT.2.1
  have hscT_lo : ∀ s ∈ Set.Icc (1 / 3 : ℝ) (1 / 2), s ≤ 42 / 100 →
      score (X + 2) (Q ∩ win (X + 2)) s ≤ -(25 * (m : ℝ)) := hscoreT.2.2.1
  have hscT_mid : ∀ s ∈ Set.Icc (1 / 3 : ℝ) (1 / 2), 44 / 100 ≤ s → s ≤ 46 / 100 →
      score (X + 2) (Q ∩ win (X + 2)) s = (m : ℝ) := hscoreT.2.2.2.1
  refine ⟨Q, hQ_mem_J, hequi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrX]; exact hm_ge
  · rw [hrX, hrT]
  · rw [hdX, hdT]
  · refine ⟨37 / 100, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [hrX, hscX_mid (37 / 100) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)]
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  · refine ⟨45 / 100, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [hrX, hscT_mid (45 / 100) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)]
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  · intro s hs
    rw [hrX]
    by_cases hs41 : s ≤ 41 / 100
    · exact min_le_of_right_le ((hscT_lo s hs (by linarith only [hs41])).trans (by linarith only [Nat.cast_nonneg (α := ℝ) m]))
    · exact min_le_of_left_le ((hscX_hi s hs (by linarith only [hs41])).trans (by linarith only [Nat.cast_nonneg (α := ℝ) m]))

end Nf01Proof

theorem Conjectures.TriangleLogSaving.Nf01 :
open scoped Classical in
let win := fun n : ℕ => (Finset.range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
let rough := fun n x : ℕ =>
 ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
let scale := fun n : ℕ => (n:ℝ)/(Real.log n)^2
let keep := fun (n : ℕ) (S : Finset ℕ) => S.filter fun q => rough n (n-q)
let r := fun n S => ((keep n S).card:ℝ)
let d := fun (n : ℕ) (S : Finset ℕ) =>
 (((keep n S).filter fun q => ¬ Nat.Prime (n-q)).card:ℝ)
let score := fun (n : ℕ) (S : Finset ℕ) (s : ℝ) =>
 let a := (((keep n S).filter fun q => ∃ p ∈ Finset.Icc 2 n,
   Nat.Prime p ∧ n < p^3 ∧ Real.log p ≤ s*Real.log n ∧ p ∣ n-q).card:ℝ)
 min (r n S - 4*a) (r n S + 30*a - 10*d n S)
let J₀ := Set.Icc (1/3:ℝ) (1/2)
∃ c : ℝ, 0 < c ∧ ∀ b : ℕ, ∃ k : ℕ, b ≤ k ∧ 11 ≤ k ∧
 let X : ℕ := 2^k
 let L := Real.log X
 let H := ⌈L^2⌉₊
 let lo := (X:ℝ)/2
 let hi := 3*((X:ℝ)+2*H)/4
 let J : Finset ℕ := (Finset.range (X+2*H)).filter fun (q : ℕ) => Odd q ∧ lo < (q:ℝ) ∧ (q:ℝ) ≤ hi
 ∃ Q ∈ J.powerset,
  (∀ d ∈ Finset.Icc 1 ⌊Real.log L⌋₊, ∀ a < d,
   ∀ l t : ℝ, lo ≤ l → l ≤ t → t ≤ hi → ∀ e f : Bool,
    let V := Q.filter fun q => q % d=a ∧
     (l < (q:ℝ) ∨ (e = true ∧ l = q)) ∧ ((q:ℝ) < t ∨ (f = true ∧ (q:ℝ) = t))
    let main := if Nat.Coprime a d then (∫ y in l..t, 1/Real.log y)/(Nat.totient d:ℝ) else 0
    |(V.card:ℝ)-main| ≤ Real.sqrt X * L^2) ∧
  let S := Q ∩ win X
  let T := Q ∩ win (X+2)
  c*scale X ≤ r X S ∧ r X S = r (X+2) T ∧ d X S = d (X+2) T ∧
  (∃ s ∈ J₀, r X S / 10 ≤ score X S s) ∧
  (∃ t ∈ J₀, r X S / 10 ≤ score (X+2) T t) ∧
  ∀ s ∈ J₀, min (score X S s) (score (X+2) T s) ≤ -(r X S/10) :=
  Nf01Proof.main_nf01
