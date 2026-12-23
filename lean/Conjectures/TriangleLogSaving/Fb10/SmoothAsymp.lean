import Mathlib
import Conjectures.TriangleLogSaving.Fb10.Defs
import Conjectures.TriangleLogSaving.Fb10.GrhPrimes
import Conjectures.TriangleLogSaving.Fb10.PrimeAsymp
import Conjectures.TriangleLogSaving.Fb10.Freezing
import Conjectures.TriangleLogSaving.Fb10.MinorArcs
import Conjectures.TriangleLogSaving.Fb10.MajorArcs
import Conjectures.TriangleLogSaving.Fb10.MainTerm

namespace Fb10
noncomputable section

open scoped BigOperators Classical ArithmeticFunction.vonMangoldt
open Finset Filter
open LixiangAnalyticNumberTheory.AdditiveNumberTheory

/-- Helper: `log^k (2 y) ≤ y^r` eventually. -/
lemma eventually_log_two_mul_pow_le_rpow (k : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∀ᶠ y : ℝ in atTop, (Real.log (2 * y)) ^ k ≤ y ^ r := by
  let α : ℝ := r / (2 * max (k : ℝ) 1)
  have hα : 0 < α := div_pos hr (by positivity)
  let C : ℝ := (2 / α) ^ k
  have hC : 0 < C := by positivity
  filter_upwards [eventually_ge_atTop (max 2 (C ^ (2 / r)))] with y hy
  have hy2 : 2 ≤ y := (le_max_left _ _).trans hy
  have hy1 : 1 ≤ y := by linarith
  have hyC : C ^ (2 / r) ≤ y := (le_max_right _ _).trans hy
  have hlog_le : Real.log (2 * y) ≤ (2 / α) * y ^ α := by
    have hpos : 0 < (2 * y) ^ α := Real.rpow_pos_of_pos (by linarith) α
    have hstep := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_rpow (by linarith)] at hstep
    have h1 : Real.log (2 * y) ≤ (1 / α) * (2 * y) ^ α := by
      rw [one_div_mul_eq_div, le_div_iff₀ hα]; linarith
    have h2a : (2 : ℝ) ^ α ≤ 2 := by
      have hα1 : α ≤ 1 := by
        dsimp [α]
        have hm1 : (1 : ℝ) ≤ max (k : ℝ) 1 := le_max_right _ _
        rw [div_le_one (by positivity)]; linarith
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1).trans_eq (Real.rpow_one 2)
    rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
    calc Real.log (2 * y) ≤ (1 / α) * ((2 : ℝ) ^ α * y ^ α) := h1
      _ ≤ (1 / α) * (2 * y ^ α) := by gcongr
      _ = (2 / α) * y ^ α := by ring
  have hC_le : C ≤ y ^ (r / 2) := by
    calc C = (C ^ (2 / r)) ^ (r / 2) := by
          rw [← Real.rpow_mul hC.le, show (2 / r) * (r / 2) = 1 by field_simp [hr.ne'], Real.rpow_one]
      _ ≤ y ^ (r / 2) := Real.rpow_le_rpow (by positivity) hyC (by positivity)
  have hpow_le : y ^ (α * (k : ℝ)) ≤ y ^ (r / 2) := by
    refine Real.rpow_le_rpow_of_exponent_le hy1 ?_
    have hk_le : (k : ℝ) ≤ max (k : ℝ) 1 := le_max_left _ _
    calc α * (k : ℝ) ≤ α * max (k : ℝ) 1 := mul_le_mul_of_nonneg_left hk_le hα.le
      _ = r / 2 := by dsimp [α]; field_simp [(show max (k : ℝ) 1 ≠ 0 by positivity)]
  calc (Real.log (2 * y)) ^ k ≤ ((2 / α) * y ^ α) ^ k :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le k
    _ = C * (y ^ α) ^ k := by dsimp [C]; rw [mul_pow]
    _ = C * y ^ (α * (k : ℝ)) := by congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    _ ≤ y ^ (r / 2) * y ^ (r / 2) := mul_le_mul hC_le hpow_le (by positivity) (by positivity)
    _ = y ^ (r / 2 + r / 2) := (Real.rpow_add (by linarith) _ _).symm
    _ = y ^ r := by ring_nf

/-- Asymptotic evaluation of `smoothConv ... (gD ...)` on `[Y, Y + s)`. -/
theorem smoothConv_gD_approx_asymp :
    ∃ Y₀ : ℕ, 1025 ≤ Y₀ ∧ ∀ Y s n : ℕ, Y₀ ≤ Y → 1 ≤ s → 1000 * s ≤ Y →
      Y ≤ n → n < Y + s →
      |smoothConv Y (boxA Y s) (boxB Y) (boxC Y) (boxD Y s) (gD Y (boxC Y) (boxD Y s)) n -
        (Real.log 2 / 4) * scale Y| ≤ (1 / 500 : ℝ) * scale Y := by
  obtain ⟨Y1, hY1_ge, hAsymp⟩ := prime_sum_inv_log_asymp
    (α := 1 / 3) (β := 1 / 2) le_rfl (by norm_num) le_rfl (1 / 2000) (by norm_num)
  have hev : ∀ᶠ y : ℝ in atTop,
      (10000000 : ℝ) ≤ Real.log y ∧
      2 * Real.sqrt y ≤ (1 / 10000 : ℝ) * y := by
    have h1 := Real.tendsto_log_atTop.eventually_ge_atTop (10000000 : ℝ)
    have h2 : ∀ᶠ y : ℝ in atTop, 2 * Real.sqrt y ≤ (1 / 10000 : ℝ) * y := by
      filter_upwards [eventually_ge_atTop ((20000 : ℝ) ^ 2)] with y hy
      have hsq : 20000 ≤ Real.sqrt y := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; exact hy
      have hy_nn : 0 ≤ y := by linarith [show (0 : ℝ) ≤ (20000 : ℝ) ^ 2 by norm_num]
      nlinarith [Real.sq_sqrt hy_nn, Real.sqrt_nonneg y]
    exact h1.and h2
  obtain ⟨Y2, hY2⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max Y1 (max 4000 ⌈Y2⌉₊), le_trans (by omega : 1025 ≤ 4000)
    (le_trans (le_max_left _ _) (le_max_right _ _)), ?_⟩
  intro Y s n hY hs h1000s hnlo hnhi
  have hY1 : Y1 ≤ Y := (le_max_left _ _).trans hY
  have hY4000 : 4000 ≤ Y := (le_max_left _ _).trans ((le_max_right _ _).trans hY)
  have hY1025 : 1025 ≤ Y := by omega
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  obtain ⟨hlog_big, hsqrt_small⟩ :=
    hY2 (Y : ℝ) ((Nat.le_ceil Y2).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hY)))
  set a := boxA Y s
  set b := boxB Y
  set c := boxC Y
  set d := boxD Y s
  set P := PsetD Y d
  set P0 := P.filter fun p => p ^ 2 ≤ c
  have hP_spec : ∀ p ∈ P, p.Prime ∧ Y < p ^ 3 ∧ p ^ 2 < d := fun p hp => by
    rcases mem_filter.mp hp with ⟨hpI, hpp, hsq⟩
    exact ⟨hpp, gt_cube_iff_floor_lt.mp (mem_Ioc.mp hpI).1, hsq⟩
  have hmain := smoothConv_gSemi_approx hY1025 (by omega) hnlo hnhi P P0 hP_spec
    (filter_subset _ _) (fun p hp => (mem_filter.mp hp).2)
    (fun p hp => by
      have h1 := mem_sdiff.mp hp
      by_contra hc; push Not at hc
      exact h1.2 (mem_filter.mpr ⟨h1.1, hc⟩))
  set Pfull := (Finset.Ioc ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ ⌊(Y : ℝ) ^ (1 / 2 : ℝ)⌋₊).filter Nat.Prime
  have hP0_sub_full : P0 ⊆ Pfull := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpP, hpsq⟩
    have hsp := hP_spec p hpP
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt_cube_iff_floor_lt.mpr hsp.2.1, Nat.le_floor ?_⟩, hsp.1⟩
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (Nat.cast_nonneg p) hY_pos.le]
    exact_mod_cast (hpsq.trans (by unfold c boxC; omega))
  have hdiff_sum : |∑ p ∈ P0, (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (p : ℝ))) -
      ∑ p ∈ Pfull, (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (p : ℝ)))| ≤
      360 / (Real.log (Y : ℝ)) ^ 2 := by
    rw [← Finset.sum_sdiff hP0_sub_full, sub_add_cancel_right, abs_neg]
    have hnn : 0 ≤ ∑ p ∈ Pfull \ P0, (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (p : ℝ))) := by
      refine Finset.sum_nonneg fun p hp => ?_
      rcases mem_filter.mp (mem_sdiff.mp hp).1 with ⟨hpI, hpp⟩
      have hpsq : p ^ 2 ≤ Y := by
        have h1 : (p : ℝ) ≤ Real.sqrt (Y : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          exact (by exact_mod_cast (mem_Ioc.mp hpI).2 : (p : ℝ) ≤ (⌊(Y : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℝ)).trans
            (Nat.floor_le (by positivity))
        exact_mod_cast (Real.le_sqrt (Nat.cast_nonneg p) hY_pos.le).mp h1
      have hhalf := log_div_p1_ge_half (by omega) hpp.pos hpsq
      have hlog_pos : 0 < Real.log ((Y : ℝ) / (p : ℝ)) := by linarith
      positivity
    rw [abs_of_nonneg hnn]
    set Rsq := ⌊Real.sqrt (Y : ℝ)⌋₊
    have hRsq16 : 16 ≤ Rsq := Nat.le_floor (by rw [Real.le_sqrt (by norm_num) hY_pos.le]; exact_mod_cast (show 256 ≤ Y by omega))
    have hsubR : Pfull \ P0 ⊆ (Finset.Ioc 0 Rsq).filter Nat.Prime := fun p hp => by
      rcases mem_filter.mp (mem_sdiff.mp hp).1 with ⟨hpI, hpp⟩
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpp.pos, ?_⟩, hpp⟩
      have hEq : ⌊(Y : ℝ) ^ (1 / 2 : ℝ)⌋₊ = Rsq := by dsimp [Rsq]; rw [Real.sqrt_eq_rpow]
      rw [← hEq]; exact (mem_Ioc.mp hpI).2
    have hcard_diff : ((Pfull \ P0).card : ℝ) ≤ 60 * Real.sqrt (Y : ℝ) / Real.log (Y : ℝ) := by
      have h1 := (show ((Pfull \ P0).card : ℝ) ≤ (((Ioc 0 Rsq).filter Nat.Prime).card : ℝ) by
        exact_mod_cast card_le_card hsubR).trans (card_primes_Ioc_le hRsq16)
      have hRsq_le : (Rsq : ℝ) ≤ Real.sqrt (Y : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
      have hRsq_ge : (Y : ℝ) ^ (1 / 3 : ℝ) ≤ (Rsq : ℝ) := by
        have hsq32 : 32 ≤ Real.sqrt (Y : ℝ) := by rw [Real.le_sqrt (by norm_num) hY_pos.le]; exact_mod_cast (show 1024 ≤ Y by omega)
        have hRsq_gt : Real.sqrt (Y : ℝ) / 2 ≤ (Rsq : ℝ) := by linarith [Nat.lt_floor_add_one (Real.sqrt (Y : ℝ))]
        have hY16 : 2 ≤ (Y : ℝ) ^ (1 / 6 : ℝ) := by
          have : (2 : ℝ) ^ (6 : ℕ) ≤ (Y : ℝ) := by exact_mod_cast (show 64 ≤ Y by omega)
          have hr := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 6)
          rwa [← Real.rpow_natCast (2 : ℝ) 6, ← Real.rpow_mul (by norm_num),
            show ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
        have hmul : 2 * (Y : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt (Y : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          calc 2 * (Y : ℝ) ^ (1 / 3 : ℝ) ≤ (Y : ℝ) ^ (1 / 6 : ℝ) * (Y : ℝ) ^ (1 / 3 : ℝ) := by gcongr
            _ = (Y : ℝ) ^ ((1 / 6 : ℝ) + 1 / 3) := (Real.rpow_add hY_pos _ _).symm
            _ = (Y : ℝ) ^ (1 / 2 : ℝ) := by norm_num
        linarith
      have hlog_Rsq : Real.log (Y : ℝ) / 3 ≤ Real.log (Rsq : ℝ) := by
        have h := Real.log_le_log (Real.rpow_pos_of_pos hY_pos _) hRsq_ge
        rw [Real.log_rpow hY_pos] at h; linarith
      calc ((Pfull \ P0).card : ℝ) ≤ 20 * (Rsq : ℝ) / Real.log (Rsq : ℝ) := h1
        _ ≤ 20 * Real.sqrt (Y : ℝ) / (Real.log (Y : ℝ) / 3) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hlog_Rsq
        _ = 60 * Real.sqrt (Y : ℝ) / Real.log (Y : ℝ) := by ring
    have hterm_le : ∀ p ∈ Pfull \ P0,
        (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (p : ℝ))) ≤ 6 / (Real.sqrt (Y : ℝ) * Real.log (Y : ℝ)) := by
      intro p hp
      rcases mem_sdiff.mp hp with ⟨hpf, hnp0⟩
      rcases mem_filter.mp hpf with ⟨hpI, hpp⟩
      have hpsq_Y : p ^ 2 ≤ Y := by
        have h1 : (p : ℝ) ≤ Real.sqrt (Y : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          exact (by exact_mod_cast (mem_Ioc.mp hpI).2 : (p : ℝ) ≤ (⌊(Y : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℝ)).trans
            (Nat.floor_le (by positivity))
        exact_mod_cast (Real.le_sqrt (Nat.cast_nonneg p) hY_pos.le).mp h1
      have hgt_c : c < p ^ 2 := by
        by_contra hle; push Not at hle
        have hlt_d : p ^ 2 < d := by unfold c d boxC boxD at *; omega
        have hp_le_d : p ≤ d := by have := hpp.one_lt.le; nlinarith
        exact hnp0 (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hpI).1, hp_le_d⟩, hpp, hlt_d⟩, hle⟩)
      have hp_ge : Real.sqrt (Y : ℝ) / 3 ≤ (p : ℝ) := by
        have h9c : Y ≤ 9 * p ^ 2 := by unfold c boxC at hgt_c; omega
        have h9R : (Y : ℝ) ≤ (3 * (p : ℝ)) ^ 2 := by
          have : (Y : ℝ) ≤ 9 * (p : ℝ) ^ 2 := by exact_mod_cast h9c
          linarith [show (3 * (p : ℝ)) ^ 2 = 9 * (p : ℝ) ^ 2 by ring]
        have hsq := Real.sqrt_le_sqrt h9R
        rw [Real.sqrt_sq (by positivity)] at hsq; linarith
      have hhalf := log_div_p1_ge_half (by omega) hpp.pos hpsq_Y
      calc (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (p : ℝ)))
          ≤ 1 / ((Real.sqrt (Y : ℝ) / 3) * (Real.log (Y : ℝ) / 2)) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul hp_ge hhalf (by positivity) (Nat.cast_nonneg p))
        _ = 6 / (Real.sqrt (Y : ℝ) * Real.log (Y : ℝ)) := by ring
    calc ∑ p ∈ Pfull \ P0, (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (p : ℝ)))
        ≤ ∑ _p ∈ Pfull \ P0, (6 / (Real.sqrt (Y : ℝ) * Real.log (Y : ℝ))) := Finset.sum_le_sum hterm_le
      _ = ((Pfull \ P0).card : ℝ) * (6 / (Real.sqrt (Y : ℝ) * Real.log (Y : ℝ))) := by simp [nsmul_eq_mul]
      _ ≤ (60 * Real.sqrt (Y : ℝ) / Real.log (Y : ℝ)) * (6 / (Real.sqrt (Y : ℝ) * Real.log (Y : ℝ))) := by gcongr
      _ = 360 / (Real.log (Y : ℝ)) ^ 2 := by field_simp [(Real.sqrt_pos.mpr hY_pos).ne', hlogY_pos.ne']; ring
  have hasymp_Y := hAsymp Y hY1
  have hlog_eq : Real.log (((1 / 2 : ℝ) * (1 - 1 / 3)) / ((1 / 3) * (1 - 1 / 2))) = Real.log 2 := by
    congr 1; norm_num
  rw [hlog_eq] at hasymp_Y
  have hP0_asymp : |∑ p ∈ P0, (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (p : ℝ))) -
      Real.log 2 / Real.log (Y : ℝ)| ≤ (1 / 1000 : ℝ) / Real.log (Y : ℝ) := by
    have htri := abs_sub_le
      (∑ p ∈ P0, (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (p : ℝ))))
      (∑ p ∈ Pfull, (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (p : ℝ))))
      (Real.log 2 / Real.log (Y : ℝ))
    have h360 : 360 / (Real.log (Y : ℝ)) ^ 2 ≤ (1 / 2000 : ℝ) / Real.log (Y : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hlogY_pos]; nlinarith
    have hsum : (1 / 2000 : ℝ) / Real.log (Y : ℝ) + (1 / 2000 : ℝ) / Real.log (Y : ℝ) =
        (1 / 1000 : ℝ) / Real.log (Y : ℝ) := by ring
    linarith
  have hba_diff : |((b - a : ℕ) : ℝ) - (Y : ℝ) / 4| ≤ (s : ℝ) + 4 := by
    have h1 : 4 * (b - a) ≤ Y + 4 * s + 16 := by unfold a b boxA boxB; omega
    have h2 : Y ≤ 4 * (b - a) + 4 * s + 16 := by unfold a b boxA boxB; omega
    have h1R : 4 * ((b - a : ℕ) : ℝ) ≤ (Y : ℝ) + 4 * (s : ℝ) + 16 := by exact_mod_cast h1
    have h2R : (Y : ℝ) ≤ 4 * ((b - a : ℕ) : ℝ) + 4 * (s : ℝ) + 16 := by exact_mod_cast h2
    rw [abs_le]; constructor <;> linarith
  have hba_le : ((b - a : ℕ) : ℝ) ≤ (Y : ℝ) / 3 := by
    have h1 : 3 * (b - a) ≤ Y := by unfold a b boxA boxB; omega
    have h1R : 3 * ((b - a : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast h1
    linarith
  have hprod_err : |((b - a : ℕ) : ℝ) / Real.log (Y : ℝ) *
        (∑ p ∈ P0, (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (p : ℝ)))) -
      (Real.log 2 / 4) * scale Y| ≤ (18 / 10000 : ℝ) * scale Y := by
    set S0 := ∑ p ∈ P0, (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (p : ℝ)))
    have hsplit : ((b - a : ℕ) : ℝ) / Real.log (Y : ℝ) * S0 - (Real.log 2 / 4) * scale Y =
        ((b - a : ℕ) : ℝ) / Real.log (Y : ℝ) * (S0 - Real.log 2 / Real.log (Y : ℝ)) +
        (((b - a : ℕ) : ℝ) - (Y : ℝ) / 4) * (Real.log 2 / (Real.log (Y : ℝ)) ^ 2) := by
      unfold scale; ring
    rw [hsplit]
    have ht1 : |((b - a : ℕ) : ℝ) / Real.log (Y : ℝ) * (S0 - Real.log 2 / Real.log (Y : ℝ))| ≤
        (4 / 10000 : ℝ) * scale Y := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc ((b - a : ℕ) : ℝ) / Real.log (Y : ℝ) * |S0 - Real.log 2 / Real.log (Y : ℝ)|
          ≤ ((Y : ℝ) / 3 / Real.log (Y : ℝ)) * ((1 / 1000 : ℝ) / Real.log (Y : ℝ)) := by gcongr
        _ = (1 / 3000 : ℝ) * scale Y := by unfold scale; ring
        _ ≤ (4 / 10000 : ℝ) * scale Y := mul_le_mul_of_nonneg_right (by norm_num) (by unfold scale; positivity)
    have ht2 : |(((b - a : ℕ) : ℝ) - (Y : ℝ) / 4) * (Real.log 2 / (Real.log (Y : ℝ)) ^ 2)| ≤
        (14 / 10000 : ℝ) * scale Y := by
      rw [abs_mul, abs_of_pos (div_pos (Real.log_pos (by norm_num)) (sq_pos_of_pos hlogY_pos))]
      have hs4 : (s : ℝ) + 4 ≤ (2 / 1000 : ℝ) * (Y : ℝ) := by
        have hsR : 1000 * (s : ℝ) ≤ (Y : ℝ) := by exact_mod_cast h1000s
        have hYR : (4000 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY4000
        linarith
      have hlog2_lt : Real.log 2 < (70 / 100 : ℝ) := log_two_bounds.2
      calc _ ≤ ((s : ℝ) + 4) * (Real.log 2 / (Real.log (Y : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hba_diff (by positivity)
        _ ≤ ((2 / 1000 : ℝ) * (Y : ℝ)) * ((70 / 100 : ℝ) / (Real.log (Y : ℝ)) ^ 2) := by gcongr
        _ = (14 / 10000 : ℝ) * scale Y := by unfold scale; ring
    exact (abs_add_le _ _).trans (by linarith)
  have hmain_small : 600 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 3 +
      2 * Real.sqrt (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 ≤ (2 / 10000 : ℝ) * scale Y := by
    have h1 : 600 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 3 ≤ (1 / 10000 : ℝ) * scale Y := by
      unfold scale
      rw [show (1 / 10000 : ℝ) * ((Y : ℝ) / (Real.log (Y : ℝ)) ^ 2) =
        (Y : ℝ) / (10000 * (Real.log (Y : ℝ)) ^ 2) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have : 600 * 10000 ≤ Real.log (Y : ℝ) := by linarith
      nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hY_pos.le (sq_nonneg (Real.log (Y : ℝ))))]
    have h2 : 2 * Real.sqrt (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 ≤ (1 / 10000 : ℝ) * scale Y := by
      unfold scale
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hsqrt_small (sq_nonneg _)
    linarith
  have htri := abs_sub_le
    (smoothConv Y a b c d (gD Y c d) n)
    (((b - a : ℕ) : ℝ) / Real.log (Y : ℝ) * ∑ p₁ ∈ P0, (1 : ℝ) / ((p₁ : ℝ) * Real.log ((Y : ℝ) / (p₁ : ℝ))))
    ((Real.log 2 / 4) * scale Y)
  have hmain' : |smoothConv Y a b c d (gD Y c d) n -
      ((b - a : ℕ) : ℝ) / Real.log (Y : ℝ) * ∑ p₁ ∈ P0, (1 : ℝ) / ((p₁ : ℝ) * Real.log ((Y : ℝ) / (p₁ : ℝ)))| ≤
      600 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 3 + 2 * Real.sqrt (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 := hmain
  linarith [show (2 / 10000 : ℝ) * scale Y + (18 / 10000 : ℝ) * scale Y = (1 / 500 : ℝ) * scale Y by ring]

/-- Asymptotic evaluation of `smoothConv ... (gA ...)` on `[Y, Y + s)`. -/
theorem smoothConv_gA_approx_asymp :
    ∃ Y₀ : ℕ, 1025 ≤ Y₀ ∧ ∀ Y s n : ℕ, Y₀ ≤ Y → 1 ≤ s → 1000 * s ≤ Y →
      Y ≤ n → n < Y + s →
      |smoothConv Y (boxA Y s) (boxB Y) (boxC Y) (boxD Y s) (gA Y (boxC Y) (boxD Y s)) n -
        (Real.log (4 / 3) / 4) * scale Y| ≤ (1 / 500 : ℝ) * scale Y := by
  obtain ⟨Y1, hY1_ge, hAsymp⟩ := prime_sum_inv_log_asymp
    (α := 1 / 3) (β := 2 / 5) le_rfl (by norm_num) (by norm_num) (1 / 2000) (by norm_num)
  have hev : ∀ᶠ y : ℝ in atTop,
      (10000000 : ℝ) ≤ Real.log y ∧
      2 * Real.sqrt y ≤ (1 / 10000 : ℝ) * y := by
    have h1 := Real.tendsto_log_atTop.eventually_ge_atTop (10000000 : ℝ)
    have h2 : ∀ᶠ y : ℝ in atTop, 2 * Real.sqrt y ≤ (1 / 10000 : ℝ) * y := by
      filter_upwards [eventually_ge_atTop ((20000 : ℝ) ^ 2)] with y hy
      have hsq : 20000 ≤ Real.sqrt y := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; exact hy
      have hy_nn : 0 ≤ y := by linarith [show (0 : ℝ) ≤ (20000 : ℝ) ^ 2 by norm_num]
      nlinarith [Real.sq_sqrt hy_nn, Real.sqrt_nonneg y]
    exact h1.and h2
  obtain ⟨Y2, hY2⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max Y1 (max 4000 ⌈Y2⌉₊), le_trans (by omega : 1025 ≤ 4000)
    (le_trans (le_max_left _ _) (le_max_right _ _)), ?_⟩
  intro Y s n hY hs h1000s hnlo hnhi
  have hY1 : Y1 ≤ Y := (le_max_left _ _).trans hY
  have hY4000 : 4000 ≤ Y := (le_max_left _ _).trans ((le_max_right _ _).trans hY)
  have hY1025 : 1025 ≤ Y := by omega
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  obtain ⟨hlog_big, hsqrt_small⟩ :=
    hY2 (Y : ℝ) ((Nat.le_ceil Y2).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hY)))
  set a := boxA Y s
  set b := boxB Y
  set c := boxC Y
  set d := boxD Y s
  set P := PsetA Y d
  have hP_spec : ∀ p ∈ P, p.Prime ∧ Y < p ^ 3 ∧ p ^ 2 < d := fun p hp => by
    rcases mem_filter.mp hp with ⟨hpI, hpp, _, hsq⟩
    exact ⟨hpp, gt_cube_iff_floor_lt.mp (mem_Ioc.mp hpI).1, hsq⟩
  have hP_sq_le_c : ∀ p ∈ P, p ^ 2 ≤ c := by
    intro p hp
    rcases mem_filter.mp hp with ⟨_, _, hp5, _⟩
    have h5c : Y ≤ 5 * c := by unfold c boxC; omega
    have hp10 : (p ^ 2) ^ 5 ≤ Y ^ 4 := by
      calc (p ^ 2) ^ 5 = (p ^ 5) ^ 2 := by ring
        _ ≤ (Y ^ 2) ^ 2 := Nat.pow_le_pow_left hp5 2
        _ = Y ^ 4 := by ring
    have hc5 : 3125 * Y ^ 4 ≤ 3125 * c ^ 5 := by
      calc 3125 * Y ^ 4 ≤ Y * Y ^ 4 := Nat.mul_le_mul_right _ (by omega)
        _ = Y ^ 5 := by ring
        _ ≤ (5 * c) ^ 5 := Nat.pow_le_pow_left h5c 5
        _ = 3125 * c ^ 5 := by ring
    have hpow5 : (p ^ 2) ^ 5 ≤ c ^ 5 := by omega
    by_contra hgt; push Not at hgt
    have := Nat.pow_lt_pow_left hgt (by norm_num : 5 ≠ 0); omega
  have hmain := smoothConv_gSemi_approx hY1025 (by omega) hnlo hnhi P P hP_spec
    Subset.rfl hP_sq_le_c (fun p hp => by simp at hp)
  have hP_eq_full : P = (Finset.Ioc ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ ⌊(Y : ℝ) ^ (2 / 5 : ℝ)⌋₊).filter Nat.Prime := by
    ext p
    simp only [P, PsetA, mem_filter, mem_Ioc]
    have hle_iff : p ≤ ⌊(Y : ℝ) ^ (2 / 5 : ℝ)⌋₊ ↔ p ^ 5 ≤ Y ^ 2 := by
      rw [Nat.le_floor_iff (by positivity)]
      constructor
      · intro h
        have h5 := pow_le_pow_left₀ (Nat.cast_nonneg p) h 5
        rw [← Real.rpow_natCast ((Y : ℝ) ^ (2 / 5 : ℝ)) 5, ← Real.rpow_mul hY_pos.le,
          show (2 / 5 : ℝ) * ((5 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h5
        exact_mod_cast h5
      · intro h
        have h5 : (p : ℝ) ^ (5 : ℕ) ≤ (Y : ℝ) ^ (2 : ℕ) := by exact_mod_cast h
        have hr := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
        rwa [← Real.rpow_natCast (p : ℝ) 5, ← Real.rpow_mul (Nat.cast_nonneg p),
          show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one,
          ← Real.rpow_natCast (Y : ℝ) 2, ← Real.rpow_mul hY_pos.le,
          show ((2 : ℕ) : ℝ) * (1 / 5 : ℝ) = 2 / 5 by norm_num] at hr
    constructor
    · rintro ⟨⟨h1, _⟩, hpp, hp5, _⟩
      exact ⟨⟨h1, hle_iff.mpr hp5⟩, hpp⟩
    · rintro ⟨⟨h1, h2⟩, hpp⟩
      have hp5 := hle_iff.mp h2
      have h5c : Y ≤ 5 * c := by unfold c boxC; omega
      have hpsq : p ^ 2 ≤ c := by
        have hp10 : (p ^ 2) ^ 5 ≤ Y ^ 4 := by
          calc (p ^ 2) ^ 5 = (p ^ 5) ^ 2 := by ring
            _ ≤ (Y ^ 2) ^ 2 := Nat.pow_le_pow_left hp5 2
            _ = Y ^ 4 := by ring
        have hc5 : 3125 * Y ^ 4 ≤ 3125 * c ^ 5 := by
          calc 3125 * Y ^ 4 ≤ Y * Y ^ 4 := Nat.mul_le_mul_right _ (by omega)
            _ = Y ^ 5 := by ring
            _ ≤ (5 * c) ^ 5 := Nat.pow_le_pow_left h5c 5
            _ = 3125 * c ^ 5 := by ring
        have hpow5 : (p ^ 2) ^ 5 ≤ c ^ 5 := by omega
        by_contra hgt; push Not at hgt
        have := Nat.pow_lt_pow_left hgt (by norm_num : 5 ≠ 0); omega
      have hlt_d : p ^ 2 < d := by unfold c d boxC boxD at *; omega
      have hp_le_d : p ≤ d := by have := hpp.one_lt.le; nlinarith
      exact ⟨⟨h1, hp_le_d⟩, hpp, hp5, hlt_d⟩
  have hasymp_Y := hAsymp Y hY1
  have hlog_eq : Real.log (((2 / 5 : ℝ) * (1 - 1 / 3)) / ((1 / 3) * (1 - 2 / 5))) = Real.log (4 / 3) := by
    congr 1; norm_num
  rw [hlog_eq, ← hP_eq_full] at hasymp_Y
  have hba_diff : |((b - a : ℕ) : ℝ) - (Y : ℝ) / 4| ≤ (s : ℝ) + 4 := by
    have h1 : 4 * (b - a) ≤ Y + 4 * s + 16 := by unfold a b boxA boxB; omega
    have h2 : Y ≤ 4 * (b - a) + 4 * s + 16 := by unfold a b boxA boxB; omega
    have h1R : 4 * ((b - a : ℕ) : ℝ) ≤ (Y : ℝ) + 4 * (s : ℝ) + 16 := by exact_mod_cast h1
    have h2R : (Y : ℝ) ≤ 4 * ((b - a : ℕ) : ℝ) + 4 * (s : ℝ) + 16 := by exact_mod_cast h2
    rw [abs_le]; constructor <;> linarith
  have hba_le : ((b - a : ℕ) : ℝ) ≤ (Y : ℝ) / 3 := by
    have h1 : 3 * (b - a) ≤ Y := by unfold a b boxA boxB; omega
    have h1R : 3 * ((b - a : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast h1
    linarith
  have hprod_err : |((b - a : ℕ) : ℝ) / Real.log (Y : ℝ) *
        (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (p : ℝ)))) -
      (Real.log (4 / 3) / 4) * scale Y| ≤ (18 / 10000 : ℝ) * scale Y := by
    set S0 := ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (p : ℝ)))
    have hsplit : ((b - a : ℕ) : ℝ) / Real.log (Y : ℝ) * S0 - (Real.log (4 / 3) / 4) * scale Y =
        ((b - a : ℕ) : ℝ) / Real.log (Y : ℝ) * (S0 - Real.log (4 / 3) / Real.log (Y : ℝ)) +
        (((b - a : ℕ) : ℝ) - (Y : ℝ) / 4) * (Real.log (4 / 3) / (Real.log (Y : ℝ)) ^ 2) := by
      unfold scale; ring
    rw [hsplit]
    have ht1 : |((b - a : ℕ) : ℝ) / Real.log (Y : ℝ) * (S0 - Real.log (4 / 3) / Real.log (Y : ℝ))| ≤
        (4 / 10000 : ℝ) * scale Y := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc ((b - a : ℕ) : ℝ) / Real.log (Y : ℝ) * |S0 - Real.log (4 / 3) / Real.log (Y : ℝ)|
          ≤ ((Y : ℝ) / 3 / Real.log (Y : ℝ)) * ((1 / 2000 : ℝ) / Real.log (Y : ℝ)) := by gcongr
        _ = (1 / 6000 : ℝ) * scale Y := by unfold scale; ring
        _ ≤ (4 / 10000 : ℝ) * scale Y := mul_le_mul_of_nonneg_right (by norm_num) (by unfold scale; positivity)
    have ht2 : |(((b - a : ℕ) : ℝ) - (Y : ℝ) / 4) * (Real.log (4 / 3) / (Real.log (Y : ℝ)) ^ 2)| ≤
        (14 / 10000 : ℝ) * scale Y := by
      rw [abs_mul, abs_of_pos (div_pos (Real.log_pos (by norm_num)) (sq_pos_of_pos hlogY_pos))]
      have hs4 : (s : ℝ) + 4 ≤ (2 / 1000 : ℝ) * (Y : ℝ) := by
        have hsR : 1000 * (s : ℝ) ≤ (Y : ℝ) := by exact_mod_cast h1000s
        have hYR : (4000 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY4000
        linarith
      have hlog43_lt : Real.log (4 / 3) < (70 / 100 : ℝ) := by linarith [log_four_thirds_bounds.2]
      calc _ ≤ ((s : ℝ) + 4) * (Real.log (4 / 3) / (Real.log (Y : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hba_diff (by positivity)
        _ ≤ ((2 / 1000 : ℝ) * (Y : ℝ)) * ((70 / 100 : ℝ) / (Real.log (Y : ℝ)) ^ 2) := by gcongr
        _ = (14 / 10000 : ℝ) * scale Y := by unfold scale; ring
    exact (abs_add_le _ _).trans (by linarith)
  have hmain_small : 600 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 3 +
      2 * Real.sqrt (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 ≤ (2 / 10000 : ℝ) * scale Y := by
    have h1 : 600 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 3 ≤ (1 / 10000 : ℝ) * scale Y := by
      unfold scale
      rw [show (1 / 10000 : ℝ) * ((Y : ℝ) / (Real.log (Y : ℝ)) ^ 2) =
        (Y : ℝ) / (10000 * (Real.log (Y : ℝ)) ^ 2) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have : 600 * 10000 ≤ Real.log (Y : ℝ) := by linarith
      nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hY_pos.le (sq_nonneg (Real.log (Y : ℝ))))]
    have h2 : 2 * Real.sqrt (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 ≤ (1 / 10000 : ℝ) * scale Y := by
      unfold scale; rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hsqrt_small (sq_nonneg _)
    linarith
  have htri := abs_sub_le
    (smoothConv Y a b c d (gA Y c d) n)
    (((b - a : ℕ) : ℝ) / Real.log (Y : ℝ) * ∑ p₁ ∈ P, (1 : ℝ) / ((p₁ : ℝ) * Real.log ((Y : ℝ) / (p₁ : ℝ))))
    ((Real.log (4 / 3) / 4) * scale Y)
  have hmain' : |smoothConv Y a b c d (gA Y c d) n -
      ((b - a : ℕ) : ℝ) / Real.log (Y : ℝ) * ∑ p₁ ∈ P, (1 : ℝ) / ((p₁ : ℝ) * Real.log ((Y : ℝ) / (p₁ : ℝ)))| ≤
      600 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 3 + 2 * Real.sqrt (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 := hmain
  linarith [show (2 / 10000 : ℝ) * scale Y + (18 / 10000 : ℝ) * scale Y = (1 / 500 : ℝ) * scale Y by ring]


end
end Fb10
