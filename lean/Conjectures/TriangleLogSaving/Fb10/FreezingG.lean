import Mathlib
import Conjectures.TriangleLogSaving.Fb10.FreezingCore

namespace Fb10
noncomputable section

open scoped BigOperators Classical ArithmeticFunction.vonMangoldt
open Finset

/-- Pointwise freezing bounds comparing `(Gset, Dset, Aset)` to `(Grect, Drect, Arect)`. -/
theorem freezing_pointwise_bounds {Y s n : ℕ} (hY : 1025 ≤ Y) (hs : 1 ≤ s)
    (h100s : 100 * s ≤ Y) (hnlo : Y ≤ n) (hnhi : n < Y + s) :
    |((Gset n).card : ℝ) - (Grect Y s n : ℝ)| ≤ 4 * (s : ℝ) + 2 * (Y : ℝ) ^ (2 / 3 : ℝ) + 10 ∧
    |((Dset n).card : ℝ) - (Drect Y s n : ℝ)| ≤
      4 * (s : ℝ) + 2 * (Y : ℝ) ^ (2 / 3 : ℝ) + 2 * Real.sqrt (Y : ℝ) + 10 ∧
    |((Aset n).card : ℝ) - (Arect Y s n : ℝ)| ≤
      6 * (s : ℝ) + 3 * (Y : ℝ) ^ (2 / 3 : ℝ) + 2 * Real.sqrt (Y : ℝ) + 12 := by
  set a := boxA Y s
  set b := boxB Y
  have hbn : b ≤ n := by unfold b boxB; omega
  have hba : b - a ≤ Y := by unfold a b boxA boxB; omega
  have hbdry_card : (((win n) \ Ioc a b).card : ℝ) ≤ 2 * (s : ℝ) + 4 := by
    have hsub : (win n) \ Ioc a b ⊆ Ioc (Y / 2) a ∪ Ioc b (3 * (Y + s) / 4) := by
      intro q hq
      rcases mem_sdiff.mp hq with ⟨hqw, hqnot⟩
      rcases mem_filter.mp hqw with ⟨_, h1, h2⟩
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hqnot
      rw [mem_union, mem_Ioc, mem_Ioc]
      rcases hqnot with hle | hgt
      · exact Or.inl ⟨by omega, hle⟩
      · exact Or.inr ⟨hgt, by omega⟩
    have hc : ((win n) \ Ioc a b).card ≤ (a - Y / 2) + (3 * (Y + s) / 4 - b) := by
      calc ((win n) \ Ioc a b).card
          ≤ (Ioc (Y / 2) a ∪ Ioc b (3 * (Y + s) / 4)).card := card_le_card hsub
        _ ≤ (Ioc (Y / 2) a).card + (Ioc b (3 * (Y + s) / 4)).card := card_union_le _ _
        _ = (a - Y / 2) + (3 * (Y + s) / 4 - b) := by rw [Nat.card_Ioc, Nat.card_Ioc]
    have hnat : (a - Y / 2) + (3 * (Y + s) / 4 - b) ≤ 2 * s + 4 := by
      unfold a b boxA boxB; omega
    exact_mod_cast hc.trans hnat
  have hsub_box_win : Ioc a b ⊆ win n := by
    intro q hq
    have hm := mem_box_implies_win h100s hY hnlo hnhi hq
    have hqb : q ≤ b := (mem_Ioc.mp hq).2
    exact mem_filter.mpr ⟨mem_range.mpr (by unfold b boxB at hqb; omega), hm.1, hm.2.1⟩
  have hbadP := card_badP_div_le (by omega : 16 ≤ Y) hs hbn hba
  have hbadL := card_badL_div_le (by omega : 16 ≤ Y) hs (by omega) hbn hba
  have hsq := card_prime_squares_sub_le (a := a) hbn (by omega : n ≤ 2 * Y)
  have hsymm_card : ∀ (S₁ S₂ : Finset ℕ),
      |((S₁.card : ℝ) - (S₂.card : ℝ))| ≤ ((S₁ \ S₂).card : ℝ) + ((S₂ \ S₁).card : ℝ) := by
    intro S₁ S₂
    have h1 : S₁.card ≤ S₂.card + (S₁ \ S₂).card := by
      calc S₁.card ≤ (S₂ ∪ (S₁ \ S₂)).card := card_le_card (fun x hx => by
            by_cases h : x ∈ S₂ <;> simp [h, hx])
        _ ≤ S₂.card + (S₁ \ S₂).card := card_union_le _ _
    have h2 : S₂.card ≤ S₁.card + (S₂ \ S₁).card := by
      calc S₂.card ≤ (S₁ ∪ (S₂ \ S₁)).card := card_le_card (fun x hx => by
            by_cases h : x ∈ S₁ <;> simp [h, hx])
        _ ≤ S₁.card + (S₂ \ S₁).card := card_union_le _ _
    have h1R : (S₁.card : ℝ) ≤ (S₂.card : ℝ) + ((S₁ \ S₂).card : ℝ) := by exact_mod_cast h1
    have h2R : (S₂.card : ℝ) ≤ (S₁.card : ℝ) + ((S₂ \ S₁).card : ℝ) := by exact_mod_cast h2
    rw [abs_le]; constructor <;> linarith
  -- Part 1: Gset vs Grect
  have hG : |((Gset n).card : ℝ) - (Grect Y s n : ℝ)| ≤ 4 * (s : ℝ) + 2 * (Y : ℝ) ^ (2 / 3 : ℝ) + 10 := by
    set S₁ := Gset n
    set S₂ := (Ioc a b).filter fun q => q.Prime ∧ (n - q).Prime
    have hS12 : S₁ \ S₂ ⊆ (win n) \ Ioc a b := by
      intro q hq
      rcases mem_sdiff.mp hq with ⟨hq1, hq2⟩
      rcases mem_filter.mp hq1 with ⟨hqR, hnp⟩
      rcases mem_filter.mp hqR with ⟨hqw, hqp, _⟩
      refine mem_sdiff.mpr ⟨hqw, fun hbox => hq2 (mem_filter.mpr ⟨hbox, hqp, hnp⟩)⟩
    have hS21 : S₂ \ S₁ ⊆ (Ioc a b).filter fun q =>
        ∃ p : ℕ, p.Prime ∧ Y < p ^ 3 ∧ p ^ 3 ≤ Y + s ∧ p ∣ n - q := by
      intro q hq
      rcases mem_sdiff.mp hq with ⟨hq2, hq1⟩
      rcases mem_filter.mp hq2 with ⟨hbox, hqp, hnp⟩
      have hnot_rough : ¬ rough n (n - q) := fun hr =>
        hq1 (mem_filter.mpr ⟨mem_filter.mpr ⟨hsub_box_win hbox, hqp, hr⟩, hnp⟩)
      have hge_n4 : n ≤ 4 * (n - q) := by
        have := (mem_box_implies_win h100s hY hnlo hnhi hbox).2.1; omega
      have hcube_gt : n < (n - q) ^ 3 := by
        have h1 : 4 ^ 3 * (n - q) ^ 3 = (4 * (n - q)) ^ 3 := by ring
        have h2 : n ^ 3 ≤ (4 * (n - q)) ^ 3 := Nat.pow_le_pow_left hge_n4 3
        have h3 : 64 * n < n ^ 3 := by
          have : 64 < n ^ 2 := by nlinarith
          nlinarith
        omega
      -- Wait: if n - q is prime and n < (n - q)^3, then rough n (n - q) ALWAYS holds!
      exfalso
      apply hnot_rough
      intro p _ hpp hp3 hdvd
      have heq := (Nat.prime_dvd_prime_iff_eq hpp hnp).mp hdvd
      rw [heq] at hp3; omega
    have h1 : ((S₁ \ S₂).card : ℝ) ≤ 2 * (s : ℝ) + 4 :=
      (by exact_mod_cast card_le_card hS12 : ((S₁ \ S₂).card : ℝ) ≤ (((win n) \ Ioc a b).card : ℝ)).trans hbdry_card
    have h2 : ((S₂ \ S₁).card : ℝ) ≤ 2 * (s : ℝ) + (Y : ℝ) ^ (2 / 3 : ℝ) + 2 :=
      (Nat.cast_le.mpr (card_le_card hS21)).trans hbadP
    have hS2_eq : S₂.card = Grect Y s n := rfl
    have := hsymm_card S₁ S₂
    rw [hS2_eq] at this
    have : (0 : ℝ) ≤ (Y : ℝ) ^ (2 / 3 : ℝ) := by positivity
    linarith
  -- Part 2: Dset vs Drect
  have hD : |((Dset n).card : ℝ) - (Drect Y s n : ℝ)| ≤
      4 * (s : ℝ) + 2 * (Y : ℝ) ^ (2 / 3 : ℝ) + 2 * Real.sqrt (Y : ℝ) + 10 := by
    set S₁ := Dset n
    set S₂ := (Ioc a b).filter fun q => q.Prime ∧ isD Y (n - q)
    have hS12 : S₁ \ S₂ ⊆ ((win n) \ Ioc a b) ∪
        ((Ioc a b).filter fun q => ∃ p : ℕ, p.Prime ∧ n - q = p * p) := by
      intro q hq
      rcases mem_sdiff.mp hq with ⟨hq1, hq2⟩
      rcases mem_filter.mp hq1 with ⟨hqR, hnp⟩
      rcases mem_filter.mp hqR with ⟨hqw, hqp, hr⟩
      by_cases hbox : q ∈ Ioc a b
      · refine mem_union_right _ (mem_filter.mpr ⟨hbox, ?_⟩)
        by_contra hnsq
        have hm := mem_box_implies_win h100s hY hnlo hnhi hbox
        have hisd : isD Y (n - q) :=
          rough_nonprime_decomp (by omega) hnlo (by omega) (by omega) hr hnp hnsq
        exact hq2 (mem_filter.mpr ⟨hbox, hqp, hisd⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hqw, hbox⟩)
    have hS21 : S₂ \ S₁ ⊆ (Ioc a b).filter fun q =>
        ∃ p : ℕ, p.Prime ∧ Y < p ^ 3 ∧ p ^ 3 ≤ Y + s ∧ p ∣ n - q := by
      intro q hq
      rcases mem_sdiff.mp hq with ⟨hq2, hq1⟩
      rcases mem_filter.mp hq2 with ⟨hbox, hqp, p₁, p₂, hp₁, hp₂, hp1Y, hp12, heq⟩
      have hnp : ¬ (n - q).Prime := by
        rw [heq]; intro hpr
        rcases Nat.prime_mul_iff.mp hpr with ⟨_, h1⟩ | ⟨_, h1⟩
        · exact hp₂.ne_one h1
        · exact hp₁.ne_one h1
      have hnot_rough : ¬ rough n (n - q) := fun hr =>
        hq1 (mem_filter.mpr ⟨mem_filter.mpr ⟨hsub_box_win hbox, hqp, hr⟩, hnp⟩)
      simp only [rough, not_forall, Classical.not_not] at hnot_rough
      obtain ⟨p, _, hpp, hp3, hdvd⟩ := hnot_rough
      have hpY : Y < p ^ 3 := by
        rw [heq] at hdvd
        rcases hpp.dvd_mul.mp hdvd with h1 | h2
        · rwa [(Nat.prime_dvd_prime_iff_eq hpp hp₁).mp h1]
        · rw [(Nat.prime_dvd_prime_iff_eq hpp hp₂).mp h2]
          exact hp1Y.trans_le (Nat.pow_le_pow_left hp12.le 3)
      exact mem_filter.mpr ⟨hbox, p, hpp, hpY, hp3.trans hnhi.le, hdvd⟩
    have h1 : ((S₁ \ S₂).card : ℝ) ≤ (2 * (s : ℝ) + 4) + (2 * Real.sqrt (Y : ℝ) + 1) := by
      have hc : (S₁ \ S₂).card ≤ ((win n) \ Ioc a b).card +
          ((Ioc a b).filter fun q => ∃ p : ℕ, p.Prime ∧ n - q = p * p).card :=
        (card_le_card hS12).trans (card_union_le _ _)
      have hcR : ((S₁ \ S₂).card : ℝ) ≤ (((win n) \ Ioc a b).card : ℝ) +
          (((Ioc a b).filter fun q => ∃ p : ℕ, p.Prime ∧ n - q = p * p).card : ℝ) := by
        exact_mod_cast hc
      linarith
    have h2 : ((S₂ \ S₁).card : ℝ) ≤ 2 * (s : ℝ) + (Y : ℝ) ^ (2 / 3 : ℝ) + 2 :=
      (Nat.cast_le.mpr (card_le_card hS21)).trans hbadP
    have hS2_eq : S₂.card = Drect Y s n := rfl
    have := hsymm_card S₁ S₂
    rw [hS2_eq] at this
    have : (0 : ℝ) ≤ (Y : ℝ) ^ (2 / 3 : ℝ) := by positivity
    linarith
  -- Part 3: Aset vs Arect
  have hA : |((Aset n).card : ℝ) - (Arect Y s n : ℝ)| ≤
      6 * (s : ℝ) + 3 * (Y : ℝ) ^ (2 / 3 : ℝ) + 2 * Real.sqrt (Y : ℝ) + 12 := by
    set S₁ := Aset n
    set S₂ := (Ioc a b).filter fun q => q.Prime ∧ isA Y (n - q)
    have hS12 : S₁ \ S₂ ⊆ ((win n) \ Ioc a b) ∪
        ((Ioc a b).filter fun q => ∃ p : ℕ, p.Prime ∧ n - q = p * p) ∪
        ((Ioc a b).filter fun q => ∃ l : ℕ, l.Prime ∧ Y ^ 2 < l ^ 5 ∧ l ^ 5 ≤ (Y + s) ^ 2 ∧ l ∣ n - q) := by
      intro q hq
      rcases mem_sdiff.mp hq with ⟨hq1, hq2⟩
      rcases mem_filter.mp hq1 with ⟨hqR, l, _, hlp, hl3, hl5, hdvd⟩
      rcases mem_filter.mp hqR with ⟨hqw, hqp, hr⟩
      by_cases hbox : q ∈ Ioc a b
      · by_cases hsqq : ∃ p : ℕ, p.Prime ∧ n - q = p * p
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hbox, hsqq⟩))
        · refine mem_union_right _ (mem_filter.mpr ⟨hbox, ?_⟩)
          have hm := mem_box_implies_win h100s hY hnlo hnhi hbox
          have hnp : ¬ (n - q).Prime := by
            intro hp
            have hl_eq := (Nat.prime_dvd_prime_iff_eq hlp hp).mp hdvd
            rw [hl_eq] at hl5
            have hl_ge : n ≤ 4 * (n - q) := by omega
            have h5le : n ^ 5 ≤ 1024 * n ^ 2 :=
              calc n ^ 5 ≤ (4 * (n - q)) ^ 5 := Nat.pow_le_pow_left hl_ge 5
                _ = 1024 * (n - q) ^ 5 := by ring
                _ ≤ 1024 * n ^ 2 := Nat.mul_le_mul_left 1024 hl5
            have h3le : n ^ 3 ≤ 1024 := Nat.le_of_mul_le_mul_left
              (by rw [← pow_add, show 2 + 3 = 5 by norm_num, mul_comm (n ^ 2) 1024]; exact h5le)
              (Nat.pow_pos (by omega : 0 < n))
            have h3ge : 1025 ≤ n ^ 3 := (show 1025 ≤ n by omega).trans (Nat.le_self_pow (by norm_num : 3 ≠ 0) n)
            omega
          obtain ⟨p₁, p₂, hp₁, hp₂, hp1Y, hp12, heq⟩ :=
            rough_nonprime_decomp (by omega) hnlo (by omega) (by omega) hr hnp hsqq
          have hp1_le_l : p₁ ≤ l := by
            rw [heq] at hdvd
            rcases hlp.dvd_mul.mp hdvd with h1 | h2
            · rw [(Nat.prime_dvd_prime_iff_eq hlp hp₁).mp h1]
            · rw [(Nat.prime_dvd_prime_iff_eq hlp hp₂).mp h2]; exact hp12.le
          have hp1_5_gt : Y ^ 2 < p₁ ^ 5 := by
            by_contra hc; push Not at hc
            exact hq2 (mem_filter.mpr ⟨hbox, hqp, p₁, p₂, hp₁, hp₂, hp1Y, hc, hp12, heq⟩)
          have hp1_5_le : p₁ ^ 5 ≤ (Y + s) ^ 2 :=
            (Nat.pow_le_pow_left hp1_le_l 5).trans (hl5.trans (Nat.pow_le_pow_left hnhi.le 2))
          exact ⟨p₁, hp₁, hp1_5_gt, hp1_5_le, by rw [heq]; exact dvd_mul_right _ _⟩
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hqw, hbox⟩))
    have hS21 : S₂ \ S₁ ⊆ (Ioc a b).filter fun q =>
        ∃ p : ℕ, p.Prime ∧ Y < p ^ 3 ∧ p ^ 3 ≤ Y + s ∧ p ∣ n - q := by
      intro q hq
      rcases mem_sdiff.mp hq with ⟨hq2, hq1⟩
      rcases mem_filter.mp hq2 with ⟨hbox, hqp, p₁, p₂, hp₁, hp₂, hp1Y, hp15, hp12, heq⟩
      by_cases hp13 : n < p₁ ^ 3
      · exfalso
        have hr : rough n (n - q) := by
          intro p _ hpp hp3 hdvd
          rw [heq] at hdvd
          rcases hpp.dvd_mul.mp hdvd with h1 | h2
          · rw [(Nat.prime_dvd_prime_iff_eq hpp hp₁).mp h1] at hp3; omega
          · rw [(Nat.prime_dvd_prime_iff_eq hpp hp₂).mp h2] at hp3
            have := Nat.pow_le_pow_left hp12.le 3; omega
        have hhit : hit n q := by
          have hp1_le_n : p₁ ≤ n := by
            have : p₁ < p₁ * p₂ := lt_mul_of_one_lt_right hp₁.pos hp₂.one_lt
            omega
          exact ⟨p₁, mem_Icc.mpr ⟨hp₁.two_le, hp1_le_n⟩, hp₁, hp13,
            hp15.trans (Nat.pow_le_pow_left hnlo 2), by rw [heq]; exact dvd_mul_right _ _⟩
        exact hq1 (mem_filter.mpr ⟨mem_filter.mpr ⟨hsub_box_win hbox, hqp, hr⟩, hhit⟩)
      · exact mem_filter.mpr ⟨hbox, p₁, hp₁, hp1Y, (Nat.le_of_not_lt hp13).trans hnhi.le,
          by rw [heq]; exact dvd_mul_right _ _⟩
    have h1 : ((S₁ \ S₂).card : ℝ) ≤ (2 * (s : ℝ) + 4) + (2 * Real.sqrt (Y : ℝ) + 1) +
        (2 * (s : ℝ) + (Y : ℝ) ^ (2 / 3 : ℝ) + 2) := by
      have hc : (S₁ \ S₂).card ≤ ((win n) \ Ioc a b).card +
          ((Ioc a b).filter fun q => ∃ p : ℕ, p.Prime ∧ n - q = p * p).card +
          ((Ioc a b).filter fun q => ∃ l : ℕ, l.Prime ∧ Y ^ 2 < l ^ 5 ∧ l ^ 5 ≤ (Y + s) ^ 2 ∧ l ∣ n - q).card :=
        (card_le_card hS12).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      have hcR : ((S₁ \ S₂).card : ℝ) ≤ (((win n) \ Ioc a b).card : ℝ) +
          (((Ioc a b).filter fun q => ∃ p : ℕ, p.Prime ∧ n - q = p * p).card : ℝ) +
          (((Ioc a b).filter fun q => ∃ l : ℕ, l.Prime ∧ Y ^ 2 < l ^ 5 ∧ l ^ 5 ≤ (Y + s) ^ 2 ∧ l ∣ n - q).card : ℝ) := by
        exact_mod_cast hc
      linarith
    have h2 : ((S₂ \ S₁).card : ℝ) ≤ 2 * (s : ℝ) + (Y : ℝ) ^ (2 / 3 : ℝ) + 2 :=
      (Nat.cast_le.mpr (card_le_card hS21)).trans hbadP
    have hS2_eq : S₂.card = Arect Y s n := rfl
    have := hsymm_card S₁ S₂
    rw [hS2_eq] at this
    have : (0 : ℝ) ≤ (Y : ℝ) ^ (2 / 3 : ℝ) := by positivity
    linarith
  exact ⟨hG, hD, hA⟩

/-- Count of proper prime powers in `Icc 1 N` is `≤ 2 * √N * log N`. -/
lemma card_proper_prime_pows_le {N : ℕ} (hN : 2 ≤ N) :
    (((Icc 1 N).filter fun k => ¬ k.Prime ∧ Λ k ≠ 0).card : ℝ) ≤
      2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  set B := (Icc 1 N).filter fun k => ¬ k.Prime ∧ Λ k ≠ 0
  have hsub : B ⊆ ((Icc 2 ⌊Real.sqrt (N : ℝ)⌋₊) ×ˢ (Icc 2 (Nat.log 2 N))).image
      (fun pr => pr.1 ^ pr.2) := by
    intro k hk
    rcases mem_filter.mp hk with ⟨hkI, hnp, hlam⟩
    have hkN := (mem_Icc.mp hkI).2
    obtain ⟨p, m, hp, hm, hpm⟩ := (isPrimePow_nat_iff k).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hlam)
    have hm2 : 2 ≤ m := by
      by_contra hlt; have hm1 : m = 1 := by omega
      subst hm1; simp only [pow_one] at hpm; exact hnp (hpm ▸ hp)
    have hpsq : p ^ 2 ≤ N := (Nat.pow_le_pow_right hp.pos hm2).trans (hpm.le.trans hkN)
    have hp_le : p ≤ ⌊Real.sqrt (N : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      rw [Real.le_sqrt (Nat.cast_nonneg p) (Nat.cast_nonneg N)]
      exact_mod_cast hpsq
    have hm_le : m ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num)
      ((Nat.pow_le_pow_left hp.two_le m).trans (hpm.le.trans hkN))
    exact mem_image.mpr ⟨(p, m), mem_product.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hp_le⟩,
      mem_Icc.mpr ⟨hm2, hm_le⟩⟩, hpm⟩
  have hc : B.card ≤ ⌊Real.sqrt (N : ℝ)⌋₊ * Nat.log 2 N := by
    calc B.card ≤ (((Icc 2 ⌊Real.sqrt (N : ℝ)⌋₊) ×ˢ (Icc 2 (Nat.log 2 N))).image _).card :=
          card_le_card hsub
      _ ≤ ((Icc 2 ⌊Real.sqrt (N : ℝ)⌋₊) ×ˢ (Icc 2 (Nat.log 2 N))).card := card_image_le
      _ = (Icc 2 ⌊Real.sqrt (N : ℝ)⌋₊).card * (Icc 2 (Nat.log 2 N)).card := card_product _ _
      _ ≤ ⌊Real.sqrt (N : ℝ)⌋₊ * Nat.log 2 N := by
          rw [Nat.card_Icc, Nat.card_Icc]; exact Nat.mul_le_mul (by omega) (by omega)
  have hfl : (⌊Real.sqrt (N : ℝ)⌋₊ : ℝ) ≤ Real.sqrt (N : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnl : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hl := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hl; nlinarith
  calc (B.card : ℝ) ≤ (⌊Real.sqrt (N : ℝ)⌋₊ : ℝ) * (Nat.log 2 N : ℝ) := by exact_mod_cast hc
    _ ≤ Real.sqrt (N : ℝ) * (2 * Real.log (N : ℝ)) := by gcongr
    _ = 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by ring

/-- Elementary bound `∑_{k ∈ Icc 1 M} (1 / √k) ≤ 2 * √M`. -/
lemma sum_inv_sqrt_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
      have hm1 : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_iff₀ hm1]
      have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (m : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        push_cast; ring
      have hle : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      nlinarith
    linarith

/-- Pointwise log-weight sandwich for `Grect` vs `wConv ... (fG Y)`. -/
theorem wConv_fG_sandwich {Y s n : ℕ} (hY : 1025 ≤ Y) (h100s : 100 * s ≤ Y)
    (hnlo : Y ≤ n) (hnhi : n < Y + s) :
    (1 - 3 / Real.log (Y : ℝ)) * (Grect Y s n : ℝ) ≤
      wConv Y (boxA Y s) (boxB Y) (boxC Y) (boxD Y s) (fG Y) n ∧
    wConv Y (boxA Y s) (boxB Y) (boxC Y) (boxD Y s) (fG Y) n ≤
      (Grect Y s n : ℝ) + 4 * Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) := by
  set a := boxA Y s
  set b := boxB Y
  set c := boxC Y
  set d := boxD Y s
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog4_lt : Real.log 4 < 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hlog5_lt : Real.log 5 < 2 := by
    have h5 : (5 : ℝ) < Real.exp 2 := by
      have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
        Nat.factorial, Nat.cast_one, div_one, pow_one, Nat.cast_mul] at this
      norm_num at this
      linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h5
  have hmem_cd : ∀ q ∈ Ioc a b, n - q ∈ Ioc c d := fun q hq =>
    (mem_box_implies_win h100s hY hnlo hnhi hq).2.2
  have hrew : wConv Y a b c d (fG Y) n =
      ∑ q ∈ Ioc a b, (Λ q / Real.log (Y : ℝ)) * (Λ (n - q) / Real.log (Y : ℝ)) := by
    unfold wConv fG
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [ite_eq_left (hmem_cd q hq)]
    ring
  rw [hrew]
  constructor
  · -- Lower bound
    set P := (Ioc a b).filter fun q => q.Prime ∧ (n - q).Prime
    calc (1 - 3 / Real.log (Y : ℝ)) * (Grect Y s n : ℝ)
        = ∑ _q ∈ P, (1 - 3 / Real.log (Y : ℝ)) := by
          unfold Grect; rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ P, (Λ q / Real.log (Y : ℝ)) * (Λ (n - q) / Real.log (Y : ℝ)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          rcases mem_filter.mp hq with ⟨hqI, hqp, hnp⟩
          rw [ArithmeticFunction.vonMangoldt_apply_prime hqp,
            ArithmeticFunction.vonMangoldt_apply_prime hnp]
          have hq_lo : (Y : ℝ) / 2 ≤ (q : ℝ) := by
            have := (mem_Ioc.mp hqI).1; unfold a boxA at this
            have : Y / 2 + 1 ≤ q := by omega
            have : (Y : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (show Y ≤ 2 * q by omega)
            linarith
          have hx_lo : (Y : ℝ) / 5 ≤ ((n - q : ℕ) : ℝ) := by
            have := (mem_Ioc.mp hqI).2; unfold b boxB at this
            have : Y ≤ 5 * (n - q) := by omega
            have : (Y : ℝ) ≤ 5 * ((n - q : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          have hlq : 1 - 1 / Real.log (Y : ℝ) ≤ Real.log (q : ℝ) / Real.log (Y : ℝ) := by
            have h1 := Real.log_le_log (by positivity) hq_lo
            rw [Real.log_div hY_pos.ne' (by norm_num)] at h1
            rw [le_div_iff₀ hlogY_pos]
            have : Real.log (Y : ℝ) - 1 ≤ Real.log (q : ℝ) := by linarith
            calc (1 - 1 / Real.log (Y : ℝ)) * Real.log (Y : ℝ) = Real.log (Y : ℝ) - 1 := by
                  field_simp [hlogY_pos.ne']
              _ ≤ Real.log (q : ℝ) := this
          have hlx : 1 - 2 / Real.log (Y : ℝ) ≤ Real.log ((n - q : ℕ) : ℝ) / Real.log (Y : ℝ) := by
            have h1 := Real.log_le_log (by positivity) hx_lo
            rw [Real.log_div hY_pos.ne' (by norm_num)] at h1
            rw [le_div_iff₀ hlogY_pos]
            have : Real.log (Y : ℝ) - 2 ≤ Real.log ((n - q : ℕ) : ℝ) := by linarith
            calc (1 - 2 / Real.log (Y : ℝ)) * Real.log (Y : ℝ) = Real.log (Y : ℝ) - 2 := by
                  field_simp [hlogY_pos.ne']
              _ ≤ Real.log ((n - q : ℕ) : ℝ) := this
          have hlogY_ge3 : 3 ≤ Real.log (Y : ℝ) := by
            rw [Real.le_log_iff_exp_le hY_pos]
            have h3 : Real.exp 3 < 30 := by
              have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
              have h2 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
              have hlt : (Real.exp 1) ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
              linarith [show (3 : ℝ) ^ 3 = 27 by norm_num]
            have : (1025 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
            linarith
          have h1nn : 0 ≤ 1 - 1 / Real.log (Y : ℝ) := by
            have : 1 / Real.log (Y : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hlogY_pos.le
            linarith
          have h2nn : 0 ≤ 1 - 2 / Real.log (Y : ℝ) := by
            have : 2 / Real.log (Y : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hlogY_pos.le
            linarith
          have hprod := mul_le_mul hlq hlx h2nn (by positivity)
          have hmul_ge : 1 - 3 / Real.log (Y : ℝ) ≤
              (1 - 1 / Real.log (Y : ℝ)) * (1 - 2 / Real.log (Y : ℝ)) := by
            have : (1 - 1 / Real.log (Y : ℝ)) * (1 - 2 / Real.log (Y : ℝ)) =
                1 - 3 / Real.log (Y : ℝ) + 2 / (Real.log (Y : ℝ)) ^ 2 := by ring
            have : 0 ≤ 2 / (Real.log (Y : ℝ)) ^ 2 := by positivity
            linarith
          exact hmul_ge.trans hprod
      _ ≤ ∑ q ∈ Ioc a b, (Λ q / Real.log (Y : ℝ)) * (Λ (n - q) / Real.log (Y : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlogY_pos.le)
              (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlogY_pos.le))
  · -- Upper bound
    have hterm_le1 : ∀ q ∈ Ioc a b,
        (Λ q / Real.log (Y : ℝ)) * (Λ (n - q) / Real.log (Y : ℝ)) ≤ 1 := by
      intro q hq
      have hqI := mem_Ioc.mp hq
      have hq_le : q ≤ Y := by unfold b boxB at hqI; omega
      have hq_pos : 0 < q := by unfold a boxA at hqI; omega
      have hxI := mem_Ioc.mp (hmem_cd q hq)
      have hx_le : n - q ≤ Y := by unfold d boxD at hxI; omega
      have hx_pos : 0 < n - q := by unfold c boxC at hxI; omega
      have h1 : Λ q / Real.log (Y : ℝ) ≤ 1 := by
        rw [div_le_one hlogY_pos]
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hq_pos) (by exact_mod_cast hq_le))
      have h2 : Λ (n - q) / Real.log (Y : ℝ) ≤ 1 := by
        rw [div_le_one hlogY_pos]
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hx_pos) (by exact_mod_cast hx_le))
      have h0 : 0 ≤ Λ q / Real.log (Y : ℝ) :=
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlogY_pos.le
      calc (Λ q / Real.log (Y : ℝ)) * (Λ (n - q) / Real.log (Y : ℝ))
          ≤ (Λ q / Real.log (Y : ℝ)) * 1 := mul_le_mul_of_nonneg_left h2 h0
        _ ≤ 1 := by linarith
    set B := (Icc 1 Y).filter fun k => ¬ k.Prime ∧ Λ k ≠ 0
    have hB_card := card_proper_prime_pows_le (show 2 ≤ Y by omega)
    calc ∑ q ∈ Ioc a b, (Λ q / Real.log (Y : ℝ)) * (Λ (n - q) / Real.log (Y : ℝ))
        ≤ ∑ q ∈ Ioc a b,
            ((if q.Prime ∧ (n - q).Prime then (1 : ℝ) else 0) +
             (if q ∈ B then (1 : ℝ) else 0) +
             (if n - q ∈ B then (1 : ℝ) else 0)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hqI := mem_Ioc.mp hq
          have hxI := mem_Ioc.mp (hmem_cd q hq)
          have hq_in : q ∈ Icc 1 Y := mem_Icc.mpr ⟨by unfold a boxA at hqI; omega,
            by unfold b boxB at hqI; omega⟩
          have hx_in : n - q ∈ Icc 1 Y := mem_Icc.mpr ⟨by unfold c boxC at hxI; omega,
            by unfold d boxD at hxI; omega⟩
          by_cases h1 : Λ q = 0
          · rw [h1, zero_div, zero_mul]; split_ifs <;> norm_num
          · by_cases h2 : Λ (n - q) = 0
            · rw [h2, zero_div, mul_zero]; split_ifs <;> norm_num
            · have ht := hterm_le1 q hq
              by_cases hp1 : q.Prime <;> by_cases hp2 : (n - q).Prime
              · simp [hp1, hp2]; split_ifs <;> linarith
              · have hB2 : n - q ∈ B := mem_filter.mpr ⟨hx_in, hp2, h2⟩
                simp [hp1, hp2, hB2]; split_ifs <;> linarith
              · have hB1 : q ∈ B := mem_filter.mpr ⟨hq_in, hp1, h1⟩
                simp [hp1, hp2, hB1]; split_ifs <;> linarith
              · have hB1 : q ∈ B := mem_filter.mpr ⟨hq_in, hp1, h1⟩
                simp [hp1, hp2, hB1]; split_ifs <;> linarith
      _ = (Grect Y s n : ℝ) + (((Ioc a b).filter fun q => q ∈ B).card : ℝ) +
            (((Ioc a b).filter fun q => n - q ∈ B).card : ℝ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_boole, Grect]; rfl
      _ ≤ (Grect Y s n : ℝ) + (B.card : ℝ) + (B.card : ℝ) := by
          have hc1 : ((Ioc a b).filter fun q => q ∈ B).card ≤ B.card :=
            card_le_card fun q hq => (mem_filter.mp hq).2
          have hc2 : ((Ioc a b).filter fun q => n - q ∈ B).card ≤ B.card := by
            refine card_le_card_of_injOn (fun q => n - q) (fun q hq => (mem_filter.mp hq).2) ?_
            intro q₁ hq₁ q₂ hq₂ heq
            dsimp only at heq
            have h1 := (mem_Ioc.mp (mem_filter.mp hq₁).1).2
            have h2 := (mem_Ioc.mp (mem_filter.mp hq₂).1).2
            unfold b boxB at h1 h2; omega
          have h1R : (((Ioc a b).filter fun q => q ∈ B).card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hc1
          have h2R : (((Ioc a b).filter fun q => n - q ∈ B).card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hc2
          linarith
      _ ≤ (Grect Y s n : ℝ) + 4 * Real.sqrt (Y : ℝ) * Real.log (Y : ℝ) := by linarith


end
end Fb10
