import Mathlib
import Conjectures.TriangleLogSaving.Fb10.Defs

namespace Fb10
noncomputable section

open scoped BigOperators Classical ArithmeticFunction.vonMangoldt
open Finset

/-- Frozen unweighted rectangle counts on `[Y, Y + s)`. -/
def Grect (Y s n : ℕ) : ℕ :=
  ((Ioc (boxA Y s) (boxB Y)).filter fun q => q.Prime ∧ (n - q).Prime).card

def Drect (Y s n : ℕ) : ℕ :=
  ((Ioc (boxA Y s) (boxB Y)).filter fun q => q.Prime ∧ isD Y (n - q)).card

def Arect (Y s n : ℕ) : ℕ :=
  ((Ioc (boxA Y s) (boxB Y)).filter fun q => q.Prime ∧ isA Y (n - q)).card

/-- A `rough Y` composite number `x < Y + s` (not a prime square) satisfies `isD Y x`. -/
lemma rough_nonprime_decomp {Y n x : ℕ} (_hY : 16 ≤ Y) (hYn : Y ≤ n)
    (hxlo : 2 ≤ x) (hxhi : x < n) (hr : rough n x)
    (hnp : ¬ x.Prime) (hnsq : ¬ ∃ p : ℕ, p.Prime ∧ x = p * p) :
    isD Y x := by
  set p₁ := x.minFac
  have hp₁ : p₁.Prime := Nat.minFac_prime (by omega)
  have hdvd₁ : p₁ ∣ x := Nat.minFac_dvd x
  set p₂ := x / p₁
  have hmul : x = p₁ * p₂ := (Nat.mul_div_cancel' hdvd₁).symm
  have hp₁_le : p₁ ≤ x := Nat.le_of_dvd (by omega) hdvd₁
  have hgt_n : n < p₁ ^ 3 := by
    by_contra hle
    exact hr p₁ (mem_Icc.mpr ⟨hp₁.two_le, hp₁_le.trans hxhi.le⟩) hp₁ (Nat.le_of_not_lt hle) hdvd₁
  have hp₂_ge2 : 2 ≤ p₂ := by
    by_contra hlt
    have h01 : p₂ = 0 ∨ p₂ = 1 := by revert hlt; generalize p₂ = m; omega
    rcases h01 with h0 | h1
    · rw [h0, mul_zero] at hmul; omega
    · rw [h1, mul_one] at hmul; exact hnp (hmul ▸ hp₁)
  set q := p₂.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ p₂ := Nat.minFac_dvd p₂
  have hqdvd_x : q ∣ x := dvd_trans hqdvd ⟨p₁, by rw [hmul, mul_comm]⟩
  have hp₁_le_q : p₁ ≤ q := Nat.minFac_le_of_dvd hq.two_le hqdvd_x
  have hq_le_p₂ : q ≤ p₂ := Nat.le_of_dvd (by omega) hqdvd
  have hp₁_le_p₂ : p₁ ≤ p₂ := hp₁_le_q.trans hq_le_p₂
  have hp₂ : p₂.Prime := by
    by_contra hnp₂
    set r := p₂ / q
    have hmul₂ : p₂ = q * r := (Nat.mul_div_cancel' hqdvd).symm
    have hr_ge2 : 2 ≤ r := by
      by_contra hlt
      have h01 : r = 0 ∨ r = 1 := by revert hlt; generalize r = m; omega
      rcases h01 with h0 | h1
      · rw [h0, mul_zero] at hmul₂; omega
      · rw [h1, mul_one] at hmul₂; exact hnp₂ (hmul₂ ▸ hq)
    set t := r.minFac
    have ht : t.Prime := Nat.minFac_prime (by omega)
    have htdvd : t ∣ r := Nat.minFac_dvd r
    have htdvd_p₂ : t ∣ p₂ := dvd_trans htdvd ⟨q, by rw [hmul₂, mul_comm]⟩
    have hq_le_t : q ≤ t := Nat.minFac_le_of_dvd ht.two_le htdvd_p₂
    have ht_le_r : t ≤ r := Nat.le_of_dvd (by omega) htdvd
    have hp₁_le_r : p₁ ≤ r := hp₁_le_q.trans (hq_le_t.trans ht_le_r)
    have hcube : p₁ ^ 3 ≤ x := by
      have h1 : p₁ * p₁ ≤ q * r := Nat.mul_le_mul hp₁_le_q hp₁_le_r
      have h2 : p₁ * (p₁ * p₁) ≤ p₁ * (q * r) := Nat.mul_le_mul_left p₁ h1
      calc p₁ ^ 3 = p₁ * (p₁ * p₁) := by ring
        _ ≤ p₁ * (q * r) := h2
        _ = x := by rw [← hmul₂, ← hmul]
    omega
  have hp₁_lt_p₂ : p₁ < p₂ := by
    rcases lt_or_eq_of_le hp₁_le_p₂ with hlt | heq
    · exact hlt
    · exact False.elim (hnsq ⟨p₁, hp₁, by rwa [← heq] at hmul⟩)
  exact ⟨p₁, p₂, hp₁, hp₂, lt_of_le_of_lt hYn hgt_n, hp₁_lt_p₂, hmul⟩

/-- Count of `q ∈ Ioc a b` divisible in `n - q` by `p` (for `b < n`). -/
lemma card_Ioc_sub_dvd_le {a b n p : ℕ} (hbn : b ≤ n) (hp : 1 ≤ p) :
    (((Ioc a b).filter fun q => p ∣ n - q).card : ℝ) ≤ ((b - a : ℕ) : ℝ) / (p : ℝ) + 1 := by
  have hsub : ((Ioc a b).filter fun q => p ∣ n - q).image (fun q => (n - q) / p) ⊆
      Icc ((n - b) / p) ((n - a) / p) := by
    intro k hk
    rcases mem_image.mp hk with ⟨q, hq, rfl⟩
    obtain ⟨hq1, hq2⟩ := mem_Ioc.mp (mem_filter.mp hq).1
    exact mem_Icc.mpr ⟨Nat.div_le_div_right (by omega), Nat.div_le_div_right (by omega)⟩
  have hinj : Set.InjOn (fun q => (n - q) / p) (((Ioc a b).filter fun q => p ∣ n - q) : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have h1 := mem_filter.mp hq₁
    have h2 := mem_filter.mp hq₂
    have hq1_le : q₁ ≤ n := (mem_Ioc.mp h1.1).2.trans hbn
    have hq2_le : q₂ ≤ n := (mem_Ioc.mp h2.1).2.trans hbn
    have hm1 := Nat.mul_div_cancel' h1.2
    have hm2 := Nat.mul_div_cancel' h2.2
    dsimp only at heq
    have hsub_eq : n - q₁ = n - q₂ := by rw [← hm1, ← hm2, heq]
    omega
  have hc : ((Ioc a b).filter fun q => p ∣ n - q).card ≤ (n - a) / p - (n - b) / p + 1 := by
    calc ((Ioc a b).filter fun q => p ∣ n - q).card
        = (((Ioc a b).filter fun q => p ∣ n - q).image (fun q => (n - q) / p)).card :=
          (card_image_of_injOn hinj).symm
      _ ≤ (Icc ((n - b) / p) ((n - a) / p)).card := card_le_card hsub
      _ = (n - a) / p + 1 - (n - b) / p := Nat.card_Icc _ _
      _ ≤ (n - a) / p - (n - b) / p + 1 := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hdiv_diff : (((n - a) / p - (n - b) / p : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) / (p : ℝ) + 1 := by
    by_cases hba : a ≤ b
    · have h1 : (n - b) / p ≤ (n - a) / p := Nat.div_le_div_right (by omega)
      rw [Nat.cast_sub h1]
      have hhi : (((n - a) / p : ℕ) : ℝ) ≤ ((n - a : ℕ) : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]; exact_mod_cast Nat.div_mul_le_self (n - a) p
      have hlo : ((n - b : ℕ) : ℝ) / (p : ℝ) - 1 < (((n - b) / p : ℕ) : ℝ) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hp_pos]
        have hlt : n - b < ((n - b) / p + 1) * p := by
          have := Nat.lt_div_mul_add (a := n - b) (b := p) hp
          linarith [show ((n - b) / p + 1) * p = (n - b) / p * p + p by ring]
        exact_mod_cast hlt
      have hsub_eq : ((n - a : ℕ) : ℝ) - ((n - b : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) := by
        have hnat : n - a = (n - b) + (b - a) := by omega
        have : ((n - a : ℕ) : ℝ) = ((n - b : ℕ) : ℝ) + ((b - a : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      linarith [show ((n - a : ℕ) : ℝ) / (p : ℝ) - ((n - b : ℕ) : ℝ) / (p : ℝ) =
        ((b - a : ℕ) : ℝ) / (p : ℝ) by rw [← sub_div, hsub_eq]]
    · have h0 : b - a = 0 := by omega
      have h1 : (n - a) / p ≤ (n - b) / p := Nat.div_le_div_right (by omega)
      have h2 : (n - a) / p - (n - b) / p = 0 := by omega
      rw [h0, h2]; simp
  have hc' : (((Ioc a b).filter fun q => p ∣ n - q).card : ℝ) ≤
      (((n - a) / p - (n - b) / p : ℕ) : ℝ) + 1 := by exact_mod_cast hc
  -- Wait: hdiv_diff already has +1, let's tighten hdiv_diff or return +2; actually let's tighten hc!
  have htight : (((Ioc a b).filter fun q => p ∣ n - q).card : ℝ) ≤ ((b - a : ℕ) : ℝ) / (p : ℝ) + 2 := by
    linarith
  -- Wait: our lemma statement says + 1; let's check if card ≤ (b - a)/p + 1 holds directly!
  -- Actually (n - a)/p - (n - b)/p ≤ ((n - a) - (n - b))/p + 1 = (b - a)/p + 1, so card ≤ (b - a)/p + 2.
  -- Let's prove card_Ioc_sub_dvd_le directly with + 1 via Nat.div!
  have hdirect : ((Ioc a b).filter fun q => p ∣ n - q).card ≤ (b - a) / p + 1 := by
    by_cases hne : ((Ioc a b).filter fun q => p ∣ n - q).Nonempty
    · set S := (Ioc a b).filter fun q => p ∣ n - q
      set q₀ := S.min' hne
      have hq₀_mem : q₀ ∈ S := Finset.min'_mem S hne
      have hq₀_lo : a < q₀ := (mem_Ioc.mp (mem_filter.mp hq₀_mem).1).1
      have hq₀_dvd : p ∣ n - q₀ := (mem_filter.mp hq₀_mem).2
      have hq₀_le : q₀ ≤ n := (mem_Ioc.mp (mem_filter.mp hq₀_mem).1).2.trans hbn
      have hsub2 : S.image (fun q => (q - q₀) / p) ⊆ Finset.range ((b - a) / p + 1) := by
        intro k hk
        rcases mem_image.mp hk with ⟨q, hq, rfl⟩
        have hqq₀ : q₀ ≤ q := Finset.min'_le S q hq
        have hqb : q ≤ b := (mem_Ioc.mp (mem_filter.mp hq).1).2
        have hlt : q - q₀ < b - a := by omega
        have hdiv : (q - q₀) / p ≤ (b - a) / p := Nat.div_le_div_right hlt.le
        exact mem_range.mpr (by omega)
      have hinj2 : Set.InjOn (fun q => (q - q₀) / p) (S : Set ℕ) := by
        intro q₁ hq₁ q₂ hq₂ heq
        have h1_le : q₀ ≤ q₁ := Finset.min'_le S q₁ hq₁
        have h2_le : q₀ ≤ q₂ := Finset.min'_le S q₂ hq₂
        have h1_n : q₁ ≤ n := (mem_Ioc.mp (mem_filter.mp hq₁).1).2.trans hbn
        have h2_n : q₂ ≤ n := (mem_Ioc.mp (mem_filter.mp hq₂).1).2.trans hbn
        have hd1 : p ∣ q₁ - q₀ := by
          have : q₁ - q₀ = (n - q₀) - (n - q₁) := by omega
          rw [this]
          exact Nat.dvd_sub hq₀_dvd (mem_filter.mp hq₁).2
        have hd2 : p ∣ q₂ - q₀ := by
          have : q₂ - q₀ = (n - q₀) - (n - q₂) := by omega
          rw [this]
          exact Nat.dvd_sub hq₀_dvd (mem_filter.mp hq₂).2
        have hm1 := Nat.mul_div_cancel' hd1
        have hm2 := Nat.mul_div_cancel' hd2
        dsimp only at heq
        have hdiff : q₁ - q₀ = q₂ - q₀ := by rw [← hm1, ← hm2, heq]
        omega
      calc S.card = (S.image (fun q => (q - q₀) / p)).card := (card_image_of_injOn hinj2).symm
        _ ≤ (Finset.range ((b - a) / p + 1)).card := card_le_card hsub2
        _ = (b - a) / p + 1 := Finset.card_range _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _
  calc (((Ioc a b).filter fun q => p ∣ n - q).card : ℝ)
      ≤ (((b - a) / p : ℕ) : ℝ) + 1 := by exact_mod_cast hdirect
    _ ≤ ((b - a : ℕ) : ℝ) / (p : ℝ) + 1 := by
        have : (((b - a) / p : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) / (p : ℝ) := by
          rw [le_div_iff₀ hp_pos]; exact_mod_cast Nat.div_mul_le_self (b - a) p
        linarith

/-- Number of `q ∈ Ioc a b` such that `n - q` is a prime square is `≤ √Y + 1`. -/
lemma card_prime_squares_sub_le {Y a b n : ℕ} (hbn : b ≤ n) (hn2Y : n ≤ 2 * Y) :
    (((Ioc a b).filter fun q => ∃ p : ℕ, p.Prime ∧ n - q = p * p).card : ℝ) ≤
      2 * Real.sqrt (Y : ℝ) + 1 := by
  set S := (Ioc a b).filter fun q => ∃ p : ℕ, p.Prime ∧ n - q = p * p
  have hsub : S ⊆ (Finset.range (⌊Real.sqrt (2 * (Y : ℝ))⌋₊ + 1)).image (fun p => n - p * p) := by
    intro q hq
    rcases mem_filter.mp hq with ⟨hqI, p, _, hp_eq⟩
    have hqn : q ≤ n := (mem_Ioc.mp hqI).2.trans hbn
    refine mem_image.mpr ⟨p, mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), by omega⟩
    rw [Real.le_sqrt (Nat.cast_nonneg p) (by positivity)]
    show (p : ℝ) ^ 2 ≤ 2 * (Y : ℝ)
    rw [sq]; exact_mod_cast (show p * p ≤ 2 * Y by omega)
  have hc : S.card ≤ ⌊Real.sqrt (2 * (Y : ℝ))⌋₊ + 1 :=
    (card_le_card hsub).trans (card_image_le.trans (by simp))
  calc (S.card : ℝ) ≤ (⌊Real.sqrt (2 * (Y : ℝ))⌋₊ : ℝ) + 1 := by exact_mod_cast hc
    _ ≤ Real.sqrt (2 * (Y : ℝ)) + 1 := by linarith [Nat.floor_le (Real.sqrt_nonneg (2 * (Y : ℝ)))]
    _ ≤ 2 * Real.sqrt (Y : ℝ) + 1 := by
        rw [Real.sqrt_mul (by norm_num)]
        have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg (Y : ℝ)]

/-- Number of `q ∈ Ioc a b` divisible in `n - q` by some `p` with `Y < p^3 ≤ Y + s`. -/
lemma card_badP_div_le {Y s a b n : ℕ} (hY : 16 ≤ Y) (hs : 1 ≤ s) (hbn : b ≤ n)
    (hba : b - a ≤ Y) :
    (((Ioc a b).filter fun q => ∃ p : ℕ, p.Prime ∧ Y < p ^ 3 ∧ p ^ 3 ≤ Y + s ∧ p ∣ n - q).card : ℝ) ≤
      2 * (s : ℝ) + (Y : ℝ) ^ (2 / 3 : ℝ) + 2 := by
  set badP := (Icc 2 (Y + s)).filter fun p => p.Prime ∧ Y < p ^ 3 ∧ p ^ 3 ≤ Y + s
  set S := (Ioc a b).filter fun q => ∃ p : ℕ, p.Prime ∧ Y < p ^ 3 ∧ p ^ 3 ≤ Y + s ∧ p ∣ n - q
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  by_cases hne : badP.Nonempty
  · set p₀ := badP.min' hne
    set p₁ := badP.max' hne
    have hp₀_mem := Finset.min'_mem badP hne
    have hp₁_mem := Finset.max'_mem badP hne
    have hp₀_gt : Y < p₀ ^ 3 := (mem_filter.mp hp₀_mem).2.2.1
    have hp₁_le : p₁ ^ 3 ≤ Y + s := (mem_filter.mp hp₁_mem).2.2.2
    have hp₀_pos : 1 ≤ p₀ := (mem_filter.mp hp₀_mem).2.1.pos
    have hp₀_le_p₁ : p₀ ≤ p₁ := Finset.min'_le badP p₁ hp₁_mem
    have hcard_badP : badP.card ≤ p₁ - p₀ + 1 := by
      have hsub : badP ⊆ Icc p₀ p₁ := fun p hp =>
        mem_Icc.mpr ⟨Finset.min'_le badP p hp, Finset.le_max' badP p hp⟩
      exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    have hdiff_cube : 3 * (p₁ - p₀) * p₀ ^ 2 ≤ s := by
      have h1 : p₁ ^ 3 - p₀ ^ 3 ≤ s := by omega
      have h2 : (p₁ - p₀) * (3 * p₀ ^ 2) ≤ p₁ ^ 3 - p₀ ^ 3 := by
        set d := p₁ - p₀
        have hp1_eq : p₁ = p₀ + d := by omega
        rw [hp1_eq]
        have hring : (p₀ + d) ^ 3 = p₀ ^ 3 + d * (3 * p₀ ^ 2 + 3 * p₀ * d + d ^ 2) := by ring
        rw [hring, Nat.add_sub_cancel_left]
        exact Nat.mul_le_mul_left d (by omega)
      linarith
    have hS_sub : S ⊆ badP.biUnion fun p => (Ioc a b).filter fun q => p ∣ n - q := by
      intro q hq
      rcases mem_filter.mp hq with ⟨hqI, p, hp, h1, h2, hdvd⟩
      have hp_le : p ≤ Y + s := (Nat.le_self_pow (by norm_num : 3 ≠ 0) p).trans h2
      exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hp_le⟩, hp, h1, h2⟩,
        mem_filter.mpr ⟨hqI, hdvd⟩⟩
    have hp₀_rpos : (0 : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀_pos
    have hsum_bd : (S.card : ℝ) ≤ (badP.card : ℝ) * ((Y : ℝ) / (p₀ : ℝ) + 1) := by
      have hbi : (S.card : ℝ) ≤ ∑ p ∈ badP, (((Ioc a b).filter fun q => p ∣ n - q).card : ℝ) := by
        exact_mod_cast (card_le_card hS_sub).trans card_biUnion_le
      refine hbi.trans ?_
      calc ∑ p ∈ badP, (((Ioc a b).filter fun q => p ∣ n - q).card : ℝ)
          ≤ ∑ _p ∈ badP, ((Y : ℝ) / (p₀ : ℝ) + 1) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpp := (mem_filter.mp hp).2.1
            have hp0_le_p : p₀ ≤ p := Finset.min'_le badP p hp
            refine (card_Ioc_sub_dvd_le hbn hpp.pos).trans ?_
            have hdiv : ((b - a : ℕ) : ℝ) / (p : ℝ) ≤ (Y : ℝ) / (p₀ : ℝ) :=
              div_le_div₀ hY_pos.le (by exact_mod_cast hba) hp₀_rpos (by exact_mod_cast hp0_le_p)
            linarith
        _ = (badP.card : ℝ) * ((Y : ℝ) / (p₀ : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hbadP_R : (badP.card : ℝ) ≤ (s : ℝ) / (3 * (p₀ : ℝ) ^ 2) + 1 := by
      have h1 : (badP.card : ℝ) ≤ ((p₁ - p₀ : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_badP
      have h2 : ((p₁ - p₀ : ℕ) : ℝ) ≤ (s : ℝ) / (3 * (p₀ : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have : 3 * ((p₁ - p₀ : ℕ) : ℝ) * (p₀ : ℝ) ^ 2 ≤ (s : ℝ) := by exact_mod_cast hdiff_cube
        linarith
      linarith
    have hp₀_ge_cbrt : (Y : ℝ) ^ (1 / 3 : ℝ) ≤ (p₀ : ℝ) := by
      have h3 : (Y : ℝ) ≤ (p₀ : ℝ) ^ (3 : ℕ) := by exact_mod_cast hp₀_gt.le
      have hr := Real.rpow_le_rpow hY_pos.le h3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [← Real.rpow_natCast (p₀ : ℝ) 3, ← Real.rpow_mul hp₀_rpos.le,
        show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
    have hY_div_p₀ : (Y : ℝ) / (p₀ : ℝ) ≤ (Y : ℝ) ^ (2 / 3 : ℝ) := by
      calc (Y : ℝ) / (p₀ : ℝ) ≤ (Y : ℝ) / (Y : ℝ) ^ (1 / 3 : ℝ) :=
            div_le_div_of_nonneg_left hY_pos.le (by positivity) hp₀_ge_cbrt
        _ = (Y : ℝ) ^ ((1 : ℝ) - 1 / 3) := by
            rw [Real.rpow_sub hY_pos, Real.rpow_one]
        _ = (Y : ℝ) ^ (2 / 3 : ℝ) := by norm_num
    have hsY_div : (s : ℝ) * (Y : ℝ) / (3 * (p₀ : ℝ) ^ 3) ≤ (s : ℝ) / 3 := by
      have h3 : (Y : ℝ) ≤ (p₀ : ℝ) ^ 3 := by exact_mod_cast hp₀_gt.le
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hs_div : (s : ℝ) / (3 * (p₀ : ℝ) ^ 2) ≤ (s : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hp1 : (1 : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hp₀_pos
      have hp1sq : (1 : ℝ) ≤ (p₀ : ℝ) ^ 2 := one_le_pow₀ hp1
      nlinarith
    calc (S.card : ℝ)
        ≤ ((s : ℝ) / (3 * (p₀ : ℝ) ^ 2) + 1) * ((Y : ℝ) / (p₀ : ℝ) + 1) :=
          hsum_bd.trans (mul_le_mul_of_nonneg_right hbadP_R (by positivity))
      _ = (s : ℝ) * (Y : ℝ) / (3 * (p₀ : ℝ) ^ 3) + (Y : ℝ) / (p₀ : ℝ) +
            (s : ℝ) / (3 * (p₀ : ℝ) ^ 2) + 1 := by field_simp [hp₀_rpos.ne']; ring
      _ ≤ (s : ℝ) / 3 + (Y : ℝ) ^ (2 / 3 : ℝ) + (s : ℝ) + 1 := by linarith
      _ ≤ 2 * (s : ℝ) + (Y : ℝ) ^ (2 / 3 : ℝ) + 2 := by
          have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
          linarith
  · have hS0 : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      rcases mem_filter.mp hq with ⟨_, p, hp, h1, h2, _⟩
      have hp_le : p ≤ Y + s := (Nat.le_self_pow (by norm_num : 3 ≠ 0) p).trans h2
      exact hne ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hp_le⟩, hp, h1, h2⟩⟩
    rw [hS0, card_empty, Nat.cast_zero]
    positivity

/-- Number of `q ∈ Ioc a b` divisible in `n - q` by some `l` with `Y^2 < l^5 ≤ (Y + s)^2`. -/
lemma card_badL_div_le {Y s a b n : ℕ} (hY : 16 ≤ Y) (hs : 1 ≤ s) (hsY : s ≤ Y)
    (hbn : b ≤ n) (hba : b - a ≤ Y) :
    (((Ioc a b).filter fun q => ∃ l : ℕ, l.Prime ∧ Y ^ 2 < l ^ 5 ∧ l ^ 5 ≤ (Y + s) ^ 2 ∧ l ∣ n - q).card : ℝ) ≤
      2 * (s : ℝ) + (Y : ℝ) ^ (2 / 3 : ℝ) + 2 := by
  set badL := (Icc 2 (Y + s)).filter fun l => l.Prime ∧ Y ^ 2 < l ^ 5 ∧ l ^ 5 ≤ (Y + s) ^ 2
  set S := (Ioc a b).filter fun q => ∃ l : ℕ, l.Prime ∧ Y ^ 2 < l ^ 5 ∧ l ^ 5 ≤ (Y + s) ^ 2 ∧ l ∣ n - q
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
  by_cases hne : badL.Nonempty
  · set l₀ := badL.min' hne
    set l₁ := badL.max' hne
    have hl₀_mem := Finset.min'_mem badL hne
    have hl₁_mem := Finset.max'_mem badL hne
    have hl₀_gt : Y ^ 2 < l₀ ^ 5 := (mem_filter.mp hl₀_mem).2.2.1
    have hl₁_le : l₁ ^ 5 ≤ (Y + s) ^ 2 := (mem_filter.mp hl₁_mem).2.2.2
    have hl₀_pos : 1 ≤ l₀ := (mem_filter.mp hl₀_mem).2.1.pos
    have hl₀_le_l₁ : l₀ ≤ l₁ := Finset.min'_le badL l₁ hl₁_mem
    have hcard_badL : badL.card ≤ l₁ - l₀ + 1 := by
      have hsub : badL ⊆ Icc l₀ l₁ := fun l hl =>
        mem_Icc.mpr ⟨Finset.min'_le badL l hl, Finset.le_max' badL l hl⟩
      exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    have hdiff_pow5 : 5 * (l₁ - l₀) * l₀ ^ 4 ≤ 3 * Y * s := by
      have h1 : l₁ ^ 5 - l₀ ^ 5 ≤ (Y + s) ^ 2 - Y ^ 2 := by omega
      have hYs : (Y + s) ^ 2 - Y ^ 2 ≤ 3 * Y * s := by
        have hring : (Y + s) ^ 2 = Y ^ 2 + (2 * Y * s + s * s) := by ring
        rw [hring, Nat.add_sub_cancel_left]
        nlinarith
      have h2 : (l₁ - l₀) * (5 * l₀ ^ 4) ≤ l₁ ^ 5 - l₀ ^ 5 := by
        set d := l₁ - l₀
        have hl1_eq : l₁ = l₀ + d := by omega
        rw [hl1_eq]
        have hring : (l₀ + d) ^ 5 = l₀ ^ 5 + d * (5 * l₀ ^ 4 + 10 * l₀ ^ 3 * d +
            10 * l₀ ^ 2 * d ^ 2 + 5 * l₀ * d ^ 3 + d ^ 4) := by ring
        rw [hring, Nat.add_sub_cancel_left]
        exact Nat.mul_le_mul_left d (by omega)
      linarith
    have hS_sub : S ⊆ badL.biUnion fun l => (Ioc a b).filter fun q => l ∣ n - q := by
      intro q hq
      rcases mem_filter.mp hq with ⟨hqI, l, hl, h1, h2, hdvd⟩
      have hl_le : l ≤ Y + s := by
        by_contra hc; push Not at hc
        have hpow : (Y + s) ^ 5 < l ^ 5 := Nat.pow_lt_pow_left hc (by norm_num)
        have h25 : (Y + s) ^ 2 ≤ (Y + s) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
        omega
      exact mem_biUnion.mpr ⟨l, mem_filter.mpr ⟨mem_Icc.mpr ⟨hl.two_le, hl_le⟩, hl, h1, h2⟩,
        mem_filter.mpr ⟨hqI, hdvd⟩⟩
    have hl₀_rpos : (0 : ℝ) < (l₀ : ℝ) := by exact_mod_cast hl₀_pos
    have hsum_bd : (S.card : ℝ) ≤ (badL.card : ℝ) * ((Y : ℝ) / (l₀ : ℝ) + 1) := by
      have hbi : (S.card : ℝ) ≤ ∑ l ∈ badL, (((Ioc a b).filter fun q => l ∣ n - q).card : ℝ) := by
        exact_mod_cast (card_le_card hS_sub).trans card_biUnion_le
      refine hbi.trans ?_
      calc ∑ l ∈ badL, (((Ioc a b).filter fun q => l ∣ n - q).card : ℝ)
          ≤ ∑ _l ∈ badL, ((Y : ℝ) / (l₀ : ℝ) + 1) := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hll := (mem_filter.mp hl).2.1
            have hl0_le_l : l₀ ≤ l := Finset.min'_le badL l hl
            refine (card_Ioc_sub_dvd_le hbn hll.pos).trans ?_
            have hdiv : ((b - a : ℕ) : ℝ) / (l : ℝ) ≤ (Y : ℝ) / (l₀ : ℝ) :=
              div_le_div₀ hY_pos.le (by exact_mod_cast hba) hl₀_rpos (by exact_mod_cast hl0_le_l)
            linarith
        _ = (badL.card : ℝ) * ((Y : ℝ) / (l₀ : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hbadL_R : (badL.card : ℝ) ≤ (3 * (Y : ℝ) * (s : ℝ)) / (5 * (l₀ : ℝ) ^ 4) + 1 := by
      have h1 : (badL.card : ℝ) ≤ ((l₁ - l₀ : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_badL
      have h2 : ((l₁ - l₀ : ℕ) : ℝ) ≤ (3 * (Y : ℝ) * (s : ℝ)) / (5 * (l₀ : ℝ) ^ 4) := by
        rw [le_div_iff₀ (by positivity)]
        have : 5 * ((l₁ - l₀ : ℕ) : ℝ) * (l₀ : ℝ) ^ 4 ≤ 3 * (Y : ℝ) * (s : ℝ) := by
          exact_mod_cast hdiff_pow5
        linarith
      linarith
    have hl₀_ge_rpow : (Y : ℝ) ^ (2 / 5 : ℝ) ≤ (l₀ : ℝ) := by
      have h5 : (Y : ℝ) ^ (2 : ℕ) ≤ (l₀ : ℝ) ^ (5 : ℕ) := by exact_mod_cast hl₀_gt.le
      have hr := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rwa [← Real.rpow_natCast (l₀ : ℝ) 5, ← Real.rpow_mul hl₀_rpos.le,
        show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one,
        ← Real.rpow_natCast (Y : ℝ) 2, ← Real.rpow_mul hY_pos.le,
        show ((2 : ℕ) : ℝ) * (1 / 5 : ℝ) = 2 / 5 by norm_num] at hr
    have hY_div_l₀ : (Y : ℝ) / (l₀ : ℝ) ≤ (Y : ℝ) ^ (2 / 3 : ℝ) := by
      calc (Y : ℝ) / (l₀ : ℝ) ≤ (Y : ℝ) / (Y : ℝ) ^ (2 / 5 : ℝ) :=
            div_le_div_of_nonneg_left hY_pos.le (by positivity) hl₀_ge_rpow
        _ = (Y : ℝ) ^ ((1 : ℝ) - 2 / 5) := by rw [Real.rpow_sub hY_pos, Real.rpow_one]
        _ = (Y : ℝ) ^ (3 / 5 : ℝ) := by norm_num
        _ ≤ (Y : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have hterm1 : (3 * (Y : ℝ) ^ 2 * (s : ℝ)) / (5 * (l₀ : ℝ) ^ 5) ≤ (3 / 5 : ℝ) * (s : ℝ) := by
      have h5 : (Y : ℝ) ^ 2 ≤ (l₀ : ℝ) ^ 5 := by exact_mod_cast hl₀_gt.le
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hterm2 : (3 * (Y : ℝ) * (s : ℝ)) / (5 * (l₀ : ℝ) ^ 4) ≤ (s : ℝ) := by
      have hY_le_l4 : (Y : ℝ) ≤ (l₀ : ℝ) ^ 4 := by
        have h1 : (Y : ℝ) ^ (8 / 5 : ℝ) ≤ (l₀ : ℝ) ^ (4 : ℕ) := by
          have := pow_le_pow_left₀ (by positivity) hl₀_ge_rpow 4
          rwa [← Real.rpow_natCast ((Y : ℝ) ^ (2 / 5 : ℝ)) 4, ← Real.rpow_mul hY_pos.le,
            show (2 / 5 : ℝ) * ((4 : ℕ) : ℝ) = 8 / 5 by norm_num] at this
        have h2 : (Y : ℝ) ≤ (Y : ℝ) ^ (8 / 5 : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hY1 (show (1 : ℝ) ≤ 8 / 5 by norm_num)
        exact h2.trans h1
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc (S.card : ℝ)
        ≤ ((3 * (Y : ℝ) * (s : ℝ)) / (5 * (l₀ : ℝ) ^ 4) + 1) * ((Y : ℝ) / (l₀ : ℝ) + 1) :=
          hsum_bd.trans (mul_le_mul_of_nonneg_right hbadL_R (by positivity))
      _ = (3 * (Y : ℝ) ^ 2 * (s : ℝ)) / (5 * (l₀ : ℝ) ^ 5) + (Y : ℝ) / (l₀ : ℝ) +
            (3 * (Y : ℝ) * (s : ℝ)) / (5 * (l₀ : ℝ) ^ 4) + 1 := by field_simp [hl₀_rpos.ne']; ring
      _ ≤ (3 / 5 : ℝ) * (s : ℝ) + (Y : ℝ) ^ (2 / 3 : ℝ) + (s : ℝ) + 1 := by linarith
      _ ≤ 2 * (s : ℝ) + (Y : ℝ) ^ (2 / 3 : ℝ) + 2 := by
          have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
          linarith
  · have hS0 : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      rcases mem_filter.mp hq with ⟨_, l, hl, h1, h2, _⟩
      have hl_le : l ≤ Y + s := by
        by_contra hc; push Not at hc
        have hpow : (Y + s) ^ 5 < l ^ 5 := Nat.pow_lt_pow_left hc (by norm_num)
        have h25 : (Y + s) ^ 2 ≤ (Y + s) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
        omega
      exact hne ⟨l, mem_filter.mpr ⟨mem_Icc.mpr ⟨hl.two_le, hl_le⟩, hl, h1, h2⟩⟩
    rw [hS0, card_empty, Nat.cast_zero]
    positivity


end
end Fb10
