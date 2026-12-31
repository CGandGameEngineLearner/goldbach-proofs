import Conjectures.TriangleLogSaving.Gv06.Base
import Conjectures.TriangleLogSaving.Gv03.Geom

-- Uses tauTop from our GV03 and the dyadic scale idea of kamyururi's Gu03.
open Finset Filter Real
noncomputable section
namespace PairG
open CellP

private theorem constantLevel (n j : ℕ) (hj : j ≤ n)
    (hl : (2:ℝ)^j ≤ (n:ℝ)/(8*tau n))
    (hu : (n:ℝ)/(8*tau n) < (2:ℝ)^(j+1)) : mD n = 2^j := by
  unfold mD
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    split
    next h =>
      have hi : i < j+1 := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
        (lt_of_le_of_lt h hu)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    next => exact Nat.zero_le _
  · exact Finset.le_sup_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      (by unfold tau at hl; rw [ite_eq_left hl])

private theorem compareTau (N n : ℕ) (hn : 0 < n) (ha : n ≤ N) (hb : N ≤ 4*n)
    (ht : 1100 ≤ tau N) : 9*tau N ≤ 10*tau n ∧ tau n ≤ tau N := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have h : (N:ℝ) ≤ 4*n := by exact_mod_cast hb
  have hN : (tau N)^2 = Real.log N :=
    Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
  have hs : (tau n)^2 = Real.log n :=
    Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast hn))
  have hh := Real.log_le_log (hp.trans_le (by exact_mod_cast ha)) h
  rw [Real.log_mul (by norm_num) hp.ne'] at hh
  constructor
  · have h0 : 0 ≤ tau n := Real.sqrt_nonneg _
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  · exact Real.sqrt_le_sqrt (Real.log_le_log hp (by exact_mod_cast ha))

theorem geom : ∀ᶠ N : ℕ in atTop, ∃ b m : ℕ, 0 < b ∧ 0 < m ∧
   1500*b ≤ N ∧ N ≤ 4000*b ∧ 100*(b:ℝ) ≤ m*tau N ∧ m*tau N ≤ 200*b ∧
   ∀ n : ℕ, 1199*b ≤ n → n ≤ 1203*b → mD n = m := by
  filter_upwards [eventually_ge_atTop 1, tauTop.eventually (eventually_ge_atTop 1100)]
    with N hN ht
  have hp : 0 < tau N := by linarith
  have hsq : (tau N)^2 = Real.log N :=
    Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast hN))
  have h1 : 1 ≤ (N:ℝ)/(16*tau N) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < N by exact_mod_cast hN)]
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near h1 (by norm_num : (1:ℝ) < 2)
  let m := (2:ℕ)^j
  let b := m * ⌊tau N / 100⌋₊
  have hm : 0 < m := by unfold m; positivity
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have me : (m:ℝ) = 2^j := by simp [m]
  rw [← me, le_div_iff₀ (by positivity)] at hj
  rw [pow_succ, ← me, div_lt_iff₀ (by positivity)] at hj'
  have bl : 100*(b:ℝ) ≤ m*tau N := by
    unfold b
    rw [Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left
      (Nat.floor_le (show 0 ≤ tau N / 100 by positivity)) hm'.le]
  have bu : (m:ℝ)*tau N ≤ 110*b := by
    unfold b
    rw [Nat.cast_mul]
    have h : tau N ≤ 110*(⌊tau N / 100⌋₊:ℝ) := by
      linarith [Nat.lt_floor_add_one (tau N / 100)]
    linarith [mul_le_mul_of_nonneg_left h hm'.le]
  have nl : 1500*b ≤ N := by
    exact_mod_cast (show 1500*(b:ℝ) ≤ N by linarith)
  have nu : N ≤ 4000*b := by
    exact_mod_cast (show (N:ℝ) ≤ 4000*b by linarith)
  refine ⟨b, m, by omega, hm, nl, nu, bl, by linarith, ?_⟩
  intro n hn hn'
  obtain ⟨lo, hi⟩ := compareTau N n (by omega) (by omega) (by omega) ht
  have tp : 0 < tau n := by linarith
  have hmn : m ≤ n := by
    exact_mod_cast (show (m:ℝ) ≤ n by
      linarith [mul_le_mul_of_nonneg_left ht hm'.le,
        show 1199*(b:ℝ) ≤ n by exact_mod_cast hn])
  apply constantLevel n j (by have : j < m := Nat.lt_two_pow_self; omega)
  · rw [← me, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hi hm'.le,
      show 1199*(b:ℝ) ≤ n by exact_mod_cast hn]
  · rw [pow_succ, ← me, div_lt_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left lo hm'.le,
      show (n:ℝ) ≤ 1203*b by exact_mod_cast hn']

end PairG
