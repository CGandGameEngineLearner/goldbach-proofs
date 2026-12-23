import Conjectures.CenterManuscripts.FujiiOriginalFailure.Basic
import Mathlib.Analysis.Calculus.SmoothSeries

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Filter Set Topology
namespace Fujii

def derivTerm (j n : ℕ) (x : ℝ) : ℝ :=
  (-primeCoeff n * (-(n : ℝ)) ^ j) * Real.exp (-x * n)

private theorem norm_derivTerm_le (j n : ℕ) {d x : ℝ} (hd : d ≤ x) :
    ‖derivTerm j n x‖ ≤ n ^ j * Real.exp (-d * n) := by
  simp only [derivTerm, Real.norm_eq_abs, abs_mul, abs_neg, abs_pow, Nat.abs_cast,
    abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-x * n) ≤ Real.exp (-d * n) := Real.exp_le_exp.mpr <|
    mul_le_mul_of_nonneg_right (neg_le_neg hd) (Nat.cast_nonneg n)
  calc
    _ ≤ 1 * (n : ℝ) ^ j * Real.exp (-x * n) := by gcongr; exact abs_primeCoeff_le n
    _ ≤ _ := by rw [one_mul]; gcongr

theorem derivTerm_summable (j : ℕ) {x : ℝ} (hx : 0 < x) :
    Summable (fun n => derivTerm j n x) :=
  (Real.summable_pow_mul_exp_neg_nat_mul j hx).of_norm_bounded
    (fun n => norm_derivTerm_le j n le_rfl)

private theorem derivTerm_derivative (j n : ℕ) (x : ℝ) :
    HasDerivAt (derivTerm j n) (derivTerm (j+1) n x) x := by
  have h := (((hasDerivAt_id x).neg.mul_const (n : ℝ)).exp).const_mul
    (-primeCoeff n * (-(n : ℝ)) ^ j)
  change HasDerivAt (fun y : ℝ => (-primeCoeff n * (-(n : ℝ)) ^ j) * Real.exp (-y * n)) _ x
  convert h using 1 <;> simp [derivTerm, pow_succ, mul_assoc, mul_comm, mul_left_comm]

theorem hasDerivAt_derivSum (j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => ∑' n, derivTerm j n y) (∑' n, derivTerm (j+1) n x) x := by
  have hmem : x ∈ Ioi (x / 2) := by simp; linarith
  exact hasDerivAt_tsum_of_isPreconnected (Real.summable_pow_mul_exp_neg_nat_mul (j+1) (half_pos hx))
    isOpen_Ioi isPreconnected_Ioi (fun n y _ => derivTerm_derivative j n y)
    (fun n _ hy => norm_derivTerm_le (j+1) n (le_of_lt hy)) hmem (derivTerm_summable j hx) hmem

theorem iteratedDeriv_orderOne (j : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv j orderOne x = ∑' n, derivTerm j n x := by
  induction j generalizing x with
  | zero => simp [iteratedDeriv_zero, derivTerm, orderOne]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have h : iteratedDeriv j orderOne =ᶠ[𝓝 x] (fun y => ∑' n, derivTerm j n y) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using ih hy
    exact h.deriv_eq.trans (hasDerivAt_derivSum j hx).deriv

end Fujii
