import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

namespace Conjectures.Goldbach.Type2ProductCutoff_aux

noncomputable def logRank (L : ℝ) (a : ℕ) : ℤ := ⌊L * Real.log a⌋

noncomputable def logThreshold (L : ℝ) (n : ℕ) : ℤ :=
  ⌊L * Real.log ((n : ℝ) + 1 / 2)⌋

theorem log_gap (n : ℕ) :
    (1 / 2 : ℝ) / ((n : ℝ) + 1) ≤
      Real.log ((n : ℝ) + 1) - Real.log ((n : ℝ) + 1 / 2) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmid : 0 < (n : ℝ) + 1 / 2 := by linarith
  have hnext : 0 < (n : ℝ) + 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hmid hnext)
  rw [Real.log_div hmid.ne' hnext.ne'] at h
  have hratio : ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1) +
      (1 / 2) / ((n : ℝ) + 1) = 1 := by
    rw [← add_div]
    convert div_self hnext.ne' using 1
    ring
  linarith

end Conjectures.Goldbach.Type2ProductCutoff_aux

namespace Conjectures.Goldbach

open Type2ProductCutoff_aux

/-- Separate a sharp product cutoff into a threshold on two integer ranks.
One scale works for every target below a fixed upper bound. -/
theorem Type2ProductCutoff (a b n : ℕ) (L : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hL : 4 * ((n : ℝ) + 1) ≤ L) :
    a * b ≤ n ↔ logRank L a + logRank L b ≤ logThreshold L n := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hL0 : 0 ≤ L := by linarith
  have hab : 0 < (a : ℝ) * (b : ℝ) := mul_pos haR hbR
  have hlog := Real.log_mul haR.ne' hbR.ne'
  constructor
  · intro h
    have hm : (a : ℝ) * (b : ℝ) ≤ n := by exact_mod_cast h
    have hbound := Real.log_le_log hab
      (show (a : ℝ) * (b : ℝ) ≤ (n : ℝ) + 1 / 2 by linarith)
    unfold logRank logThreshold
    apply Int.le_floor.mpr
    push_cast
    calc
      (⌊L * Real.log a⌋ : ℝ) + (⌊L * Real.log b⌋ : ℝ)
          ≤ L * Real.log a + L * Real.log b :=
        add_le_add (Int.floor_le _) (Int.floor_le _)
      _ = L * Real.log ((a : ℝ) * (b : ℝ)) := by rw [hlog, mul_add]
      _ ≤ L * Real.log ((n : ℝ) + 1 / 2) := mul_le_mul_of_nonneg_left hbound hL0
  · intro h
    by_contra! hnot
    have hm : (n : ℝ) + 1 ≤ (a : ℝ) * (b : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hnot
    have hnext : 0 < (n : ℝ) + 1 := by linarith
    have hbound := Real.log_le_log hnext hm
    have hscaled := mul_le_mul_of_nonneg_left (log_gap n) hL0
    have htwo : (2 : ℝ) ≤ L * ((1 / 2) / ((n : ℝ) + 1)) := by
      rw [← mul_div_assoc, le_div_iff₀ hnext]
      linarith
    have hlower : L * Real.log ((n : ℝ) + 1 / 2) + 2 ≤
        L * Real.log a + L * Real.log b := by
      rw [← mul_add, ← hlog]
      linarith only [htwo.trans hscaled, mul_le_mul_of_nonneg_left hbound hL0]
    have hupper : (logRank L a : ℝ) + (logRank L b : ℝ) ≤
        (logThreshold L n : ℝ) := by exact_mod_cast h
    have hcut := Int.floor_le (L * Real.log ((n : ℝ) + 1 / 2))
    change (logThreshold L n : ℝ) ≤ _ at hcut
    have hfa : L * Real.log a < (logRank L a : ℝ) + 1 := Int.lt_floor_add_one _
    have hfb : L * Real.log b < (logRank L b : ℝ) + 1 := Int.lt_floor_add_one _
    linarith only [hlower, hupper, hcut, hfa, hfb]

/-- The two factors can now receive separate cyclic Fourier phases. -/
theorem Type2ProductCutoff_aux.fourier (a b n M : ℕ) [NeZero M] (L : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hL : 4 * ((n : ℝ) + 1) ≤ L)
    (h0 : 0 ≤ logRank L a + logRank L b) (hM : logRank L a + logRank L b < M) :
    let F : ZMod M → ℂ := fun r => if (r.val : ℤ) ≤ logThreshold L n then 1 else 0
    (if a * b ≤ n then (1 : ℂ) else 0) =
      ∑ k : ZMod M, ((M : ℂ)⁻¹ * ZMod.dft F k) *
        ZMod.stdAddChar (k * (logRank L a : ZMod M)) *
        ZMod.stdAddChar (k * (logRank L b : ZMod M)) := by
  intro F
  let r : ZMod M := (↑(logRank L a + logRank L b) : ZMod M)
  have hr : (r.val : ℤ) = logRank L a + logRank L b := by
    dsimp only [r]
    rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 hM]
  have hvalue : (if a * b ≤ n then (1 : ℂ) else 0) = F r := by
    dsimp only [F]
    simp only [hr, Type2ProductCutoff a b n L ha hb hL]
  rw [hvalue]
  have hinv := congrFun (ZMod.dft.symm_apply_apply F) r
  rw [ZMod.invDFT_apply] at hinv
  rw [← hinv, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hr' : r = (logRank L a : ZMod M) + (logRank L b : ZMod M) := by
    simp only [r, Int.cast_add]
  rw [hr', mul_add, AddChar.map_add_eq_mul, smul_eq_mul]
  ring

end Conjectures.Goldbach
