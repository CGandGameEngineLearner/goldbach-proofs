import Conjectures.Cuts.Refute92d1305f419496a992206c8f.FlipCost
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Mass
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Moment
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Clean
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.PerturbBase

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace AsymG

open scoped Topology


private theorem sumSquare {n : ℕ} (g : Room n) (f : ℤ → ℝ) :
    (∑ d ∈ W n, (d:ℝ)*f d)^2 ≤ 3*n^3*cost n f := by
  apply le_trans (sum_mul_sq_le_sq_mul_sq (W n) (fun d => (d:ℝ)) f)
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ _d ∈ W n, (n:ℝ)^2 := by
      refine sum_le_sum fun d hd => ?_
      have hh : |d| ≤ (n:ℤ) := abs_le.mpr (mem_Icc.mp hd)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hh) _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (win g) (sq_nonneg _)).trans (le_of_eq (by ring))

private theorem volMain {n : ℕ} (g : Room n) :
    (z n 17 * z n 25 * n)^2 = vol n 84 * n^3 := by
  rw [g.zz,g.zz,g.vv,div_mul_div_comm,div_mul_eq_mul_div,div_pow,div_mul_eq_mul_div]
  rw [← pow_add, ← pow_mul]
  norm_num
  ring

theorem lower : ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, Step n D → ∀ C, ready n C →
    vol n 85 ≤ cost n (gain (nextC n D C) (B n)) := by
  filter_upwards [room,mass,small] with n g hh he
  intro D s C r
  have ev : Even D := even_iff_two_dvd.mpr (dvd_trans (dvd_mul_right 2 (modN n)) s.dvd)
  have hk := keep_low g s C (hh.2 D s.hi ev) (he D s C r)
  have hB : z n 17 ≤ ((B n).card:ℝ) := by rw [core_card];exact hh.1
  have hd : (n:ℝ) ≤ 32*D := by exact_mod_cast s.low
  have hm := sumSquare g (gain (nextC n D C) (B n))
  rw [moment g s r] at hm
  have hl : z n 17*z n 25*n ≤
      32*(2*((B n).card:ℝ)*D*(keep n D C).card) := by
    refine le_trans (mul_le_mul (mul_le_mul hB hk (g.zp 25).le (by positivity)) hd
      (by positivity) (by positivity)) ?_
    exact le_of_eq (by ring)
  have hz : (0:ℝ) ≤ z n 17 * z n 25 * n :=
    mul_nonneg (mul_nonneg (g.zp _).le (g.zp _).le) g.np.le
  have heq := pow_le_pow_left₀ hz hl 2
  rw [volMain g, mul_pow (32:ℝ)] at heq
  have hbig : 3072 * vol n 85 ≤ vol n 84 := by
    exact (mul_le_mul_of_nonneg_right (by linarith only [g.big] : (3072:ℝ) ≤ T n)
      (g.vp _).le).trans (g.vstep (by decide))
  apply le_of_mul_le_mul_right _ (pow_pos g.np 3)
  linarith only [mul_le_mul_of_nonneg_right hbig (pow_nonneg g.np.le 3),hm,heq]

end AsymG
