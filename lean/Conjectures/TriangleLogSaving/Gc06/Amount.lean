import Mathlib

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GL05 with original credits.
-- Adapted from our GQ03 with original credits.
-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

private lemma amountRoom (q : ℕ) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, r * (log N)^q ≤ c*N := by
  have b := (isLittleO_log_rpow_rpow_atTop q (by norm_num : (0:ℝ)<1)).bound
    (show 0 < c/r by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually b] with N h
  have hl := log_natCast_nonneg N
  rw [rpow_natCast,norm_of_nonneg (pow_nonneg hl q),rpow_one,
    norm_of_nonneg (Nat.cast_nonneg _),div_mul_eq_mul_div] at h
  rw [mul_comm r]
  exact (le_div_iff₀ hr).mp h

private lemma amountPower {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 1 ≤ x) :
    x^(11*2^k) ≤ x^((7:ℝ)*8^k+1/2) := by
  have step : 2*2^k ≤ (8:ℕ)^k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have h : (2:ℕ)^j ≤ 8^j := Nat.pow_le_pow_left (by decide) j
    rw [pow_succ,pow_succ]
    omega
  have le : (2:ℝ)*2^k ≤ 8^k := by exact_mod_cast step
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le hx ?_
  push_cast
  linarith [show (0:ℝ) ≤ 2^k by positivity]

theorem amount (k B D e : ℕ) (hk : 0 < k) (hB : 0 < B) (c : ℝ) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ c ∧ ∀ᶠ N : ℕ in atTop,
    ∃ m : ℕ, B ≤ m ∧ D ≤ m ∧ 2 ≤ m ∧
      ε*N ≤ m*(log N)^(11*2^k) ∧
      (∀ x : ℕ, c*N ≤ x*(log N)^(11*2^k) → 2*B*m ≤ x) ∧
      (∀ x : ℕ, c*N ≤ x*(log N)^(5*2^k)*(√(log N))^(6*2^k) → 2*B*m ≤ x) ∧
      (∀ x : ℕ, c*N ≤ x*(log N)^e → B ≤ x) ∧
      (log N)^(11*2^k) ≤ (log N)^((7:ℝ)*8^k+1/2) := by
  have one : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hp : (0:ℝ) < B := by positivity
  refine ⟨c/(4*B),by positivity, (div_le_self hc.le (by linarith)),?_⟩
  let q := 11*2^k
  let H := B+D+2
  have posH : (0:ℝ) < H := by unfold H; positivity
  have tr : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tr.eventually_ge_atTop 1, amountRoom (max q e) hc
    (show (0:ℝ) < H*(2*B) by positivity)] with N hL big
  have lp : 0 < log N := by linarith
  have price : (H:ℝ) * (2*B*(log N)^q) ≤ c*N := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL (le_max_left q e)) (by positivity)).trans big
  let y := c*N/(2*B*(log N)^q)
  let m := ⌊y⌋₊
  have hy : (H:ℝ) ≤ y := (le_div_iff₀ (by positivity)).mpr price
  have hm : H ≤ m := Nat.le_floor hy
  have hm2 : 2 ≤ m := by unfold H at hm; omega
  have hu : (m:ℝ) ≤ y := Nat.floor_le (posH.le.trans hy)
  have cap (x : ℕ) (hx : c*N ≤ x*(log N)^q) : 2*B*m ≤ x := by
    have lo := (le_div_iff₀ (by positivity : 0 < 2*B*(log N)^q)).mp hu
    have hq : (2:ℝ)*B*m ≤ x := le_of_mul_le_mul_right (a := (log N)^q)
      (by linarith) (by positivity)
    exact_mod_cast hq
  refine ⟨m,by unfold H at hm; omega,by unfold H at hm; omega,hm2,?_,cap,?_,?_,
    amountPower hk hL⟩
  · have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have h2 : y ≤ 2*m := (Nat.lt_floor_add_one y).le.trans
      (show (m:ℝ)+1 ≤ 2*m by linarith)
    have h3 := (div_le_iff₀ (by positivity : 0 < 2*B*(log N)^q)).mp h2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    unfold q at h3
    linarith
  · intro x hx
    apply cap
    refine hx.trans ?_
    have hs : √(log N) ≤ log N := by
      nlinarith [Real.sq_sqrt lp.le]
    rw [show q = 5*2^k+6*2^k by unfold q; omega,pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sqrt_nonneg _) hs _) (by positivity)
  · intro x hx
    have he : (B:ℝ) ≤ H*(2*B) := by
      have hH : (2:ℝ) ≤ H := by exact_mod_cast (show 2 ≤ H by unfold H; omega)
      nlinarith
    have bd := (mul_le_mul he (pow_le_pow_right₀ hL (le_max_right q e))
      (by positivity) (by positivity)).trans (big.trans hx)
    exact_mod_cast le_of_mul_le_mul_right bd (by positivity)

end TileC
