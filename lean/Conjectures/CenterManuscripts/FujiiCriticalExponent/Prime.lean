import Main
import Conjectures.Goldbach.RhSchoenfeldPiAssembly
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Prefix

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Sources: DusartBound, new tail comparison via Schoenfeld
-/

open Real
namespace Fujii.DusartBound
open EffectiveSquares ExplicitFormulaBridge

private lemma log_tail {x : ℝ} (hx : 524288 ≤ x) :
    (log x)^4 ≤ 43 * sqrt x ∧ 21 * (log x)^3 ≤ x / 5 := by
  let v := (x / 524288) ^ ((8 : ℝ)⁻¹)
  have hr : 1 ≤ x / 524288 := (le_div_iff₀ (by norm_num)).2 (by linarith)
  have hv : 1 ≤ v := one_le_rpow hr (by norm_num)
  have hvp : 0 < v := zero_lt_one.trans_le hv
  have hxv : x = 524288 * v^8 := by
    have h := rpow_inv_natCast_pow (n := 8) (show 0 ≤ x / 524288 by linarith) (by decide)
    change v^8 = x / 524288 at h
    rw [h]
    ring
  have hl : log x ≤ 13.2 * v := by
    have hc : log (524288 : ℝ) = 19 * log 2 := by
      rw [show (524288 : ℝ) = 2 ^ 19 by norm_num, log_pow]
      norm_num
    rw [hxv, log_mul (by norm_num) (pow_ne_zero _ hvp.ne'), hc, log_pow]
    norm_num
    linarith only [log_le_sub_one_of_pos hvp, log_two_lt_d9, hv]
  have hp := log_pos (show 1 < x by linarith)
  have hs : 724*v^4 ≤ sqrt x := by
    apply Real.le_sqrt_of_sq_le
    rw [hxv]
    nlinarith only [pow_nonneg hvp.le 8]
  constructor
  · calc
      _ ≤ (13.2 * v)^4 := pow_le_pow_left₀ hp.le hl 4
      _ ≤ 43 * (724 * v^4) := by nlinarith only [pow_nonneg hvp.le 4]
      _ ≤ _ := by gcongr
  · have h38 : v^3 ≤ v^8 := pow_le_pow_right₀ hv (by decide)
    calc
      _ ≤ 21 * (13.2 * v)^3 := by gcongr
      _ ≤ x / 5 := by rw [hxv]; nlinarith only [h38, pow_nonneg hvp.le 3]

private lemma schoenfeld_error {x : ℝ} (hx : 524288 ≤ x) :
    sqrt x * log x / (8 * π) + 21 ≤ 2 * (x / (log x)^3) := by
  have hx0 : 0 < x := by linarith
  have hl := log_pos (show 1 < x by linarith)
  obtain ⟨h4,h3⟩ := log_tail hx
  have hmul := mul_le_mul_of_nonneg_left h4 (sqrt_nonneg x)
  rw [show sqrt x * (43 * sqrt x) = 43 * x by
    rw [mul_left_comm, ← sq, sq_sqrt hx0.le]] at hmul
  calc
    _ ≤ sqrt x * log x / 24 + 21 := by
      gcongr
      linarith only [Real.pi_gt_three]
    _ ≤ _ := by
      rw [← mul_div_assoc, le_div_iff₀ (pow_pos hl 3)]
      linarith only [hmul,h3,hx0]

theorem prime_count_minorant : DusartLower599 := by
  intro x hx
  rcases le_total x 524887 with h | h
  · exact dusartMinorant_le_primeCount_verified hx h
  have hpi := Conjectures.Goldbach.RhSchoenfeldPiAssembly LFunction_ne_zero_of_half_lt_re x
    (by linarith)
  have hcard : (((Finset.range (Nat.floor x + 1)).filter Nat.Prime).card : ℝ) = primeCount x := by
    unfold primeCount
    exact_mod_cast Nat.primesLE_card_eq_primeCounting ⌊x⌋₊
  rw [hcard] at hpi
  have hl : 1/2 < log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog := log_le_log (by norm_num : (0 : ℝ) < 1/2) hl.le
  rw [one_div,log_inv] at hlog
  have ht : 0 ≤ ∑' k : ℕ, (log 2) ^ (k+1) /
      (((k+1 : ℕ) : ℝ) * ((k+1).factorial : ℝ)) := tsum_nonneg fun k ↦ by positivity
  have hlower := liFromTwo_thirdTerm_lower (x := x) (by linarith)
  unfold liFromTwo at hlower
  linarith only [(abs_le.mp hpi).1, ht, hlog, Real.log_two_lt_d9,
    one_half_lt_eulerMascheroniConstant, hlower, schoenfeld_error (x := x) (by linarith)]

end Fujii.DusartBound
