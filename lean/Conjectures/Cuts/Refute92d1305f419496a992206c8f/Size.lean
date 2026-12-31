import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Base

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace AsymG

open scoped Topology


def T (n : ℕ) : ℝ := log n ^ ((1:ℝ)/16)
structure Room (n : ℕ) : Prop where
  n0 : 1000000 ≤ n
  big : 1000000 ≤ T n
  more : T n ^ 500 ≤ n

variable {n : ℕ}

theorem Tpow (hn : 1 ≤ n) (i : ℕ) : T n ^ i = log n ^ ((i:ℝ)/16) := by
  have h := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  rw [T, ← rpow_mul_natCast h]
  congr 1
  ring

private theorem cap (k : ℕ) : ∀ᶠ n : ℕ in atTop, T n ^ k ≤ n := by
  have hroom := (isLittleO_log_rpow_rpow_atTop ((k:ℝ)/16)
    (show (0:ℝ)<1 by norm_num)).bound (show (0:ℝ)<1 by norm_num)
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually hroom]
    with n hn hv
  rw [Tpow hn]
  rw [Real.rpow_one, one_mul, norm_of_nonneg (by positivity : (0:ℝ) ≤ n),Real.norm_eq_abs] at hv
  exact (le_abs_self _).trans hv

theorem room : ∀ᶠ n : ℕ in atTop, Room n := by
  have h : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hT : Tendsto T atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp h
  filter_upwards [eventually_ge_atTop 1000000, hT.eventually (eventually_ge_atTop 1000000),
      cap 500] with n hn ht hv
  exact ⟨hn,ht,hv⟩

namespace Room
variable (g : Room n)
include g
theorem np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := g.n0;omega)
theorem t1 : 1 ≤ T n := by linarith only [g.big]
theorem tp : 0 < T n := by linarith only [g.big]
theorem logeq : log n = T n ^ 16 := by
  rw [Tpow (by have := g.n0;omega)]
  norm_num
theorem zz (i : ℕ) : z n i = (n:ℝ)/T n ^ i := by
  rw [z,Tpow (by have := g.n0;omega)]
theorem vv (i : ℕ) : vol n i = (n:ℝ)^3/T n ^ i := by
  rw [vol,Tpow (by have := g.n0;omega)]
theorem zp (i : ℕ) : 0 < z n i := by rw [g.zz]; exact div_pos g.np (pow_pos g.tp _)
theorem vp (i : ℕ) : 0 < vol n i := by rw [g.vv]; exact div_pos (pow_pos g.np _) (pow_pos g.tp _)
theorem zstep {i j : ℕ} (h : i < j) : T n * z n j ≤ z n i := by
  rw [g.zz,g.zz,← mul_div_assoc,div_le_div_iff₀ (pow_pos g.tp _) (pow_pos g.tp _)]
  rw [mul_comm (T n), mul_assoc,← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g.t1 h) g.np.le
theorem vstep {i j : ℕ} (h : i < j) : T n * vol n j ≤ vol n i := by
  rw [g.vv,g.vv,← mul_div_assoc,div_le_div_iff₀ (pow_pos g.tp _) (pow_pos g.tp _)]
  rw [mul_comm (T n),mul_assoc,← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g.t1 h) (pow_nonneg g.np.le _)
theorem zm {i j : ℕ} (h : i ≤ j) : z n j ≤ z n i := by
  rw [g.zz,g.zz]
  exact div_le_div_of_nonneg_left g.np.le (pow_pos g.tp _) (pow_le_pow_right₀ g.t1 h)
theorem vm {i j : ℕ} (h : i ≤ j) : vol n j ≤ vol n i := by
  rw [g.vv,g.vv]
  exact div_le_div_of_nonneg_left (pow_nonneg g.np.le _) (pow_pos g.tp _) (pow_le_pow_right₀ g.t1 h)
theorem zim {i : ℕ} (h : i ≤ 500) : 1 ≤ z n i := by
  rw [g.zz,one_le_div (pow_pos g.tp _)]
  exact (pow_le_pow_right₀ g.t1 h).trans g.more
theorem z0 : z n 0 = n := by rw [g.zz,pow_zero,div_one]
theorem three (i j k : ℕ) : z n i * z n j * z n k = vol n (i+j+k) := by
  rw [g.zz,g.zz,g.zz,g.vv,pow_add,pow_add,div_mul_div_comm,div_mul_div_comm]
  ring
end Room

end AsymG
