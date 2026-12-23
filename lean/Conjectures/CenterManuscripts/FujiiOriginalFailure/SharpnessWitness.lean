import Conjectures.CenterManuscripts.FujiiOriginalFailure.Derivatives
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Filter Set Topology
namespace Fujii


theorem expRace_moment_summable {a d : ℝ} (ha : 0 < a) (j : ℕ) (hd : 0 < d) :
    Summable (fun n : ℕ => ((n : ℝ) ^ a) ^ j * Real.exp (-d * (n : ℝ) ^ a)) := by
  have htop : Tendsto (fun n : ℕ => (n : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have htail := ((isLittleO_exp_neg_mul_rpow_atTop hd ((-2 : ℝ) / a - j)).comp_tendsto htop).bound
    (c := 1) zero_lt_one
  apply (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).of_norm_bounded_eventually_nat
  filter_upwards [htail, eventually_gt_atTop (0 : ℕ)] with n h hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfreq := Real.rpow_pos_of_pos hn' a
  change ‖Real.exp (-d * (n : ℝ) ^ a)‖ ≤ 1 * ‖((n : ℝ) ^ a) ^ ((-2 : ℝ) / a - j)‖ at h
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hfreq.le _), Real.rpow_sub hfreq, Real.rpow_natCast,
    ← Real.rpow_mul hn'.le, show a * (-2 / a) = -2 by field_simp] at h
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hfreq.le _) (Real.exp_pos _).le), mul_comm]
  exact (le_div_iff₀ (pow_pos hfreq j)).mp h

private def rescaledTerm (a : ℝ) (j n : ℕ) (z : ℝ) : ℝ :=
  -primeCoeff n * (-((n : ℝ) ^ a)) ^ j * Real.exp (-z * (n : ℝ) ^ a)

private lemma rescaledTerm_bound (a : ℝ) (j n : ℕ) {d z : ℝ} (hdz : d ≤ z) :
    ‖rescaledTerm a j n z‖ ≤ ((n : ℝ) ^ a) ^ j * Real.exp (-d * (n : ℝ) ^ a) := by
  have hn := Real.rpow_nonneg (Nat.cast_nonneg n) a
  simp only [rescaledTerm, Real.norm_eq_abs, abs_mul, abs_neg, abs_pow, abs_of_nonneg hn,
    abs_of_pos (Real.exp_pos _)]
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hdz) hn)
  calc
    _ ≤ 1 * ((n : ℝ) ^ a) ^ j * Real.exp (-z * (n : ℝ) ^ a) := by
      gcongr; exact abs_primeCoeff_le n
    _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left he (pow_nonneg hn _)

private lemma rescaledTerm_derivative (a : ℝ) (j n : ℕ) (z : ℝ) :
    HasDerivAt (rescaledTerm a j n) (rescaledTerm a (j+1) n z) z := by
  let t := (n : ℝ) ^ a
  have h := (((hasDerivAt_id z).neg.mul_const t).exp).const_mul (-primeCoeff n * (-t) ^ j)
  change HasDerivAt (fun y : ℝ => -primeCoeff n * (-t) ^ j * Real.exp (-y * t)) _ z
  convert h using 1 <;> simp [rescaledTerm, t, pow_succ, mul_assoc, mul_comm, mul_left_comm]

private lemma rescaledTerm_tsum_derivative {a z : ℝ} (ha : 0 < a) (j : ℕ) (hz : 0 < z) :
    HasDerivAt (fun y => ∑' n, rescaledTerm a j n y) (∑' n, rescaledTerm a (j+1) n z) z := by
  have hmem : z ∈ Ioi (z / 2) := by simp; linarith
  exact hasDerivAt_tsum_of_isPreconnected (expRace_moment_summable ha (j+1) (half_pos hz))
    isOpen_Ioi isPreconnected_Ioi (fun n y _ => rescaledTerm_derivative a j n y)
    (fun n _ hy => rescaledTerm_bound a (j+1) n hy.le) hmem
    ((expRace_moment_summable ha j hz).of_norm_bounded (fun n => rescaledTerm_bound a j n le_rfl)) hmem

private lemma rescaled_iteratedDeriv {a z : ℝ} (ha : 0 < a) (j : ℕ) (hz : 0 < z) :
    iteratedDeriv j (fun y : ℝ => -expRace a (y ^ (-1 / a))) z = ∑' n, rescaledTerm a j n z := by
  induction j generalizing z with
  | zero =>
    simp only [iteratedDeriv_zero, expRace, race, expKernel, ← tsum_neg]
    apply tsum_congr
    intro n
    have hscale : (z ^ (-1 / a)) ^ a = z⁻¹ := by
      rw [← Real.rpow_mul hz.le, show (-1 / a) * a = -1 by field_simp, Real.rpow_neg_one]
    rw [Real.div_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg hz.le _) a, hscale]
    simp [rescaledTerm, mul_comm z]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have h : iteratedDeriv j (fun y : ℝ => -expRace a (y ^ (-1 / a))) =ᶠ[𝓝 z]
        (fun y => ∑' n, rescaledTerm a j n y) := by
      filter_upwards [Ioi_mem_nhds hz] with y hy using ih hy
    exact h.deriv_eq.trans (rescaledTerm_tsum_derivative ha j hz).deriv


theorem expRace_rescaled_signedDeriv {a z : ℝ} (ha : 0 < a) (j : ℕ) (hz : 0 < z) :
    (-1 : ℝ) ^ j * iteratedDeriv j (fun y : ℝ => -expRace a (y ^ (-1 / a))) z =
      ∑' n : ℕ, -primeCoeff n * ((n : ℝ) ^ a) ^ j * Real.exp (-z * (n : ℝ) ^ a) := by
  rw [rescaled_iteratedDeriv ha j hz, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hs (t : ℝ) : (-1 : ℝ) ^ j * (-t) ^ j = t ^ j := by rw [← mul_pow, neg_one_mul, neg_neg]
  calc
    _ = -primeCoeff n * ((-1 : ℝ) ^ j * (-((n : ℝ) ^ a)) ^ j) * Real.exp (-z * (n : ℝ) ^ a) := by
      unfold rescaledTerm; ring
    _ = _ := by rw [hs]


private def peakWeight (a : ℝ) (n : ℕ) : ℝ :=
  let u := (n : ℝ) ^ a / (5 : ℝ) ^ a
  u * Real.exp (1 - u)

private lemma peakWeight_nonneg (a : ℝ) (n : ℕ) : 0 ≤ peakWeight a n := by
  dsimp [peakWeight]; positivity

private lemma peakWeight_five (a : ℝ) : peakWeight a 5 = 1 := by
  simp [peakWeight, (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) a).ne']

private lemma peakWeight_lt_one {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : n ≠ 5) : peakWeight a n < 1 := by
  let u := (n : ℝ) ^ a / (5 : ℝ) ^ a
  have hc := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) a
  have hne : u ≠ 1 := by
    intro h
    have he := (Real.rpow_left_inj (Nat.cast_nonneg n) (by norm_num : (0 : ℝ) ≤ 5) ha.ne').mp
      ((div_eq_one_iff_eq hc.ne').mp h)
    exact hn (by exact_mod_cast he)
  have hstrict := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
  change u * Real.exp (1 - u) < 1
  rw [← neg_sub u 1, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  linarith

private lemma peakWeight_summable {a : ℝ} (ha : 0 < a) : Summable (peakWeight a) := by
  let c := (5 : ℝ) ^ a
  have hc : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  apply ((expRace_moment_summable ha 1 (inv_pos.mpr hc)).mul_left (Real.exp 1 / c)).congr
  intro n
  change _ = (n : ℝ) ^ a / c * Real.exp (1 - (n : ℝ) ^ a / c)
  rw [show 1 - (n : ℝ) ^ a / c = 1 + -c⁻¹ * (n : ℝ) ^ a by ring, Real.exp_add, pow_one]
  ring

private lemma peak_moment (a : ℝ) (j n : ℕ) :
    -primeCoeff n * ((n : ℝ) ^ a) ^ j * Real.exp (-((j : ℝ) / (5 : ℝ) ^ a) * (n : ℝ) ^ a) =
      ((5 : ℝ) ^ a * Real.exp (-1)) ^ j * (-primeCoeff n * peakWeight a n ^ j) := by
  let c := (5 : ℝ) ^ a
  let u := (n : ℝ) ^ a / c
  have hc : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hcu : c * u = (n : ℝ) ^ a := by dsimp only [u]; field_simp
  have he : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
  have hfactor : (n : ℝ) ^ a * Real.exp (-u) = (c * Real.exp (-1)) * peakWeight a n := by
    change _ = (c * Real.exp (-1)) * (u * Real.exp (1 - u))
    rw [sub_eq_add_neg, Real.exp_add]
    calc
      _ = (c * u) * (Real.exp (-1) * Real.exp 1) * Real.exp (-u) := by rw [hcu, he, mul_one]
      _ = _ := by ring
  calc
    _ = -primeCoeff n * ((n : ℝ) ^ a * Real.exp (-u)) ^ j := by
      rw [show -((j : ℝ) / c) * (n : ℝ) ^ a = (j : ℝ) * (-u) by dsimp only [u]; ring,
        Real.exp_nat_mul, mul_pow, mul_assoc]
    _ = _ := by rw [hfactor, mul_pow]; ring


theorem expRace_rescaled_signedDeriv_limit (a : ℝ) (ha : 0 < a) :
    Tendsto (fun j : ℕ =>
      ((-1 : ℝ) ^ j * iteratedDeriv j (fun z : ℝ => -expRace a (z ^ (-1 / a)))
        ((j : ℝ) / (5 : ℝ) ^ a)) / ((5 : ℝ) ^ a * Real.exp (-1)) ^ j) atTop (𝓝 (-1)) := by
  let f (j n : ℕ) : ℝ := -primeCoeff n * peakWeight a n ^ j
  let g (n : ℕ) : ℝ := if n = 5 then -1 else 0
  have hpoint (n : ℕ) : Tendsto (fun j => f j n) atTop (𝓝 (g n)) := by
    by_cases hn : n = 5
    · subst n
      have h5 : primeCoeff 5 = 1 := by norm_num [primeCoeff, ZMod.χ₄_nat_eq_if_mod_four, Nat.reduceMod]
      simp [f, g, peakWeight_five, h5]
    · simpa [f, g, hn] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (peakWeight_nonneg a n) (peakWeight_lt_one ha hn)).const_mul
          (-primeCoeff n)
  have hbound : ∀ᶠ j : ℕ in atTop, ∀ n, ‖f j n‖ ≤ peakWeight a n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj n
    have hn := peakWeight_nonneg a n
    have hle : peakWeight a n ≤ 1 := by
      rcases eq_or_ne n 5 with rfl | h
      · exact (peakWeight_five a).le
      · exact (peakWeight_lt_one ha h).le
    have hp := pow_le_pow_of_le_one hn hle hj
    simp only [f, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (pow_nonneg hn j)]
    exact (mul_le_of_le_one_left (pow_nonneg hn j) (abs_primeCoeff_le n)).trans (by simpa using hp)
  have hsum := tendsto_tsum_of_dominated_convergence (f := f) (g := g) (peakWeight_summable ha) hpoint hbound
  have hg : (∑' n, g n) = -1 := by
    rw [tsum_eq_single (5 : ℕ) (fun n hn => by simp [g, hn])]; simp [g]
  rw [hg] at hsum
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
  have hc := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) a
  have hz := div_pos (Nat.cast_pos.mpr hj : (0 : ℝ) < j) hc
  symm
  rw [expRace_rescaled_signedDeriv ha j hz]
  apply (div_eq_iff (pow_pos (mul_pos hc (Real.exp_pos _)) j).ne').mpr
  rw [← tsum_mul_right]
  exact tsum_congr fun n => (peak_moment a j n).trans (mul_comm _ _)


theorem expRace_rescaled_signedDeriv_eventually_neg (a : ℝ) (ha : 0 < a) :
    ∀ᶠ j : ℕ in atTop, (-1 : ℝ) ^ j * iteratedDeriv j (fun z : ℝ => -expRace a (z ^ (-1 / a)))
      ((j : ℝ) / (5 : ℝ) ^ a) < 0 := by
  filter_upwards [(expRace_rescaled_signedDeriv_limit a ha).eventually
    (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with j hj
  exact lt_of_not_ge fun h => (not_lt_of_ge (div_nonneg h (by positivity))) hj


theorem expRace_rescaled_not_completelyMonotone (a : ℝ) (ha : 0 < a) :
    ¬ CompletelyMonotone (fun z : ℝ => -expRace a (z ^ (-1 / a))) := by
  intro h
  obtain ⟨j, hj, hneg⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (expRace_rescaled_signedDeriv_eventually_neg a ha)).exists
  have hz := div_pos (Nat.cast_pos.mpr hj : (0 : ℝ) < j)
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) a)
  exact (not_lt_of_ge (h.2 j _ hz)) hneg

end Fujii
