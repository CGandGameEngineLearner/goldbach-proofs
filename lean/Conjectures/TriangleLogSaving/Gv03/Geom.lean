import Conjectures.TriangleLogSaving.Gv03.Grid
import Conjectures.TriangleLogSaving.Gu03

-- Dyadic scale from kamyururi's Gu03.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace CellP

theorem tauTop : Tendsto tau atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem geom : ∀ᶠ n : ℕ in atTop,
    1024 ≤ n ∧ 2 ≤ tau n ∧ 2 * boundP n < n ∧ cutoff (tau n) ≤ boundP n ∧
    0 < step n ∧ (∃ j : ℕ, step n = 2^j) ∧
    n ≤ 5 * (seg n).card ∧ extent n ≤ 10 * tau n ∧
    (freq n : ℝ) ≤ extent n ∧ extent n ≤ (freq n : ℝ)+1 := by
  filter_upwards [eventually_ge_atTop 1024, tauTop.eventually (eventually_ge_atTop 2)]
    with n hn ht
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht' : 0 < tau n := by linarith
  have hl : (tau n)^2 = Real.log n :=
    Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
  have he : tau n + 1 < Real.log n := by nlinarith
  have hb : 2 * boundP n < n := by
    have hb' : (boundP n : ℝ) ≤ Real.exp (tau n) := Nat.floor_le (Real.exp_pos _).le
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h : 2 * (boundP n : ℝ) < n := by
      calc
        _ ≤ Real.exp 1 * Real.exp (tau n) := by gcongr
        _ = Real.exp (tau n + 1) := by rw [Real.exp_add, mul_comm]
        _ < n := (Real.lt_log_iff_exp_lt hn').mp he
    exact_mod_cast h
  have hc : cutoff (tau n) ≤ boundP n := by
    apply Nat.floor_mono
    linarith [Real.log_le_sub_one_of_pos ht', Real.add_one_le_exp (tau n)]
  obtain ⟨hm, ⟨j, hj⟩, hlev⟩ := SiftU3.mLevel n hn (by linarith)
  have hp : 0 < step n := Nat.mul_pos (by decide : 0 < 2) hm
  have hp' : (0:ℝ) < step n := by exact_mod_cast hp
  have hseg : n ≤ 5 * (seg n).card ∧ (seg n).card ≤ n := by
    rw [seg, Nat.card_Ico, start, finish]
    omega
  refine ⟨hn, ht, hb, hc, hp, ⟨j+1, ?_⟩, hseg.1, ?_, ?_, ?_⟩
  · rw [pow_succ', step, stepM, hj]
  · unfold extent
    apply (div_le_iff₀ hp').mpr
    have hlev' : ((seg n).card:ℝ) ≤ (⌈8 * tau n⌉₊:ℝ) * (step n:ℝ) := by
      have h : (seg n).card ≤ ⌈8 * tau n⌉₊ * step n := hseg.2.trans hlev
      exact_mod_cast h
    exact hlev'.trans (mul_le_mul_of_nonneg_right
      (by linarith [Nat.ceil_lt_add_one (show 0 ≤ 8 * tau n by positivity)]) hp'.le)
  · apply (le_div_iff₀ hp').mpr
    exact_mod_cast Nat.div_mul_le_self (seg n).card (step n)
  · apply (div_le_iff₀ hp').mpr
    rw [add_mul, one_mul]
    have h : (seg n).card < freq n * step n + step n := Nat.lt_div_mul_add hp
    exact_mod_cast h.le

end CellP
