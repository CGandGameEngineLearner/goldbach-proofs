import Conjectures.TriangleLogSaving.Mbr10.MomentError

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset Filter MBarLog
open scoped Classical RealInnerProductSpace
noncomputable section
namespace MBR

variable {K : ℕ}

def termError (k : Freq K) (z t : ℝ) : ℂ :=
  ((fracFreq k)⁻¹:ℝ) * wave (freq k) (z+t/log (ht K)) -
    (t:ℂ) * (Complex.I * wave (freq k) z)

theorem term_deriv (hk : 2 ≤ K) (k : Freq K) (z t : ℝ) :
    HasDerivAt (termError k z) (Complex.I *
      (wave (freq k) (z+t/log (ht K)) - wave (freq k) z)) t := by
  have hf := (freq_range k).1
  have hl := log_pos (ht_gt hk)
  have hw := (MBar.wave_deriv (freq k) (z+t/log (ht K))).scomp t
    (((hasDerivAt_id' t).div_const (log (ht K))).const_add z)
  have hd := (hw.const_mul (((fracFreq k)⁻¹:ℝ):ℂ)).sub
    ((hasDerivAt_id' t).ofReal_comp.mul_const (Complex.I*wave (freq k) z))
  convert hd using 1
  · rfl
  simp only [cz,Complex.real_smul,fracFreq,Complex.ofReal_div,Complex.ofReal_inv,
    Complex.ofReal_one]
  have hf' : (freq k:ℂ) ≠ 0 := by exact_mod_cast hf.ne'
  have hl' : (log (ht K):ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  field_simp

theorem term_bound (hk : 2 ≤ K) (k : Freq K) (z t : ℝ) :
    ‖Complex.I * (wave (freq k) (z+t/log (ht K)) - wave (freq k) z)‖ ≤ |t| := by
  rw [norm_mul,Complex.norm_I,one_mul]
  apply (wave_lip' (freq_range k).1.le _ _).trans
  rw [add_sub_cancel_left,abs_div,abs_of_pos (log_pos (ht_gt hk))]
  calc
    _ = fracFreq k * |t| := by unfold fracFreq; ring
    _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) (fracFreq_range hk k).2

theorem term_lip (hk : 2 ≤ K) (k : Freq K) (z t s : ℝ) :
    ‖termError k z t - termError k z s‖ ≤ (|t|+|s|)*|t-s| := by
  have hb (u : ℝ) (hu : u ∈ Set.uIcc s t) : |u| ≤ |t|+|s| := by
    rcases Set.mem_uIcc.mp hu with hu|hu <;> apply abs_le.mpr <;> constructor <;>
      linarith [le_abs_self s,le_abs_self t,neg_le_abs s,neg_le_abs t,abs_nonneg t,abs_nonneg s]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (term_deriv hk k z u).hasDerivWithinAt)
    (fun u hu => (term_bound hk k z u).trans (hb u hu))
    (convex_uIcc s t) Set.left_mem_uIcc Set.right_mem_uIcc

def residualTerm (K : ℕ) (z t : ℝ) :=
  moment K (z+t/log (ht K)) - moment K z - t • jac K z

theorem residual_lip (hk : 2 ≤ K) (z t s : ℝ) :
    ‖residualTerm K z t - residualTerm K z s‖ ≤
      √(K:ℝ)*((|t|+|s|)*|t-s|) := by
  unfold residualTerm
  rw [sub_right_comm _ (moment K z) (t • jac K z),sub_right_comm _ (moment K z) (s • jac K z),
    sub_sub_sub_cancel_right]
  simp only [moment,jac,←pairC_smul,pairC_sub]
  apply pairC_bound (by positivity)
  exact fun k => term_lip hk k z t s


end MBR
end
