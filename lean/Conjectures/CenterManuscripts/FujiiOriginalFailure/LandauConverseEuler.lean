import Conjectures.CenterManuscripts.FujiiOriginalFailure.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex Set Filter
open scoped Topology
namespace Fujii.Landau

def primeAtom (p : Nat.Primes) (s : ℂ) := (primeCoeff p.val : ℂ) * (p.val : ℂ)^(-s)
def primeSeries (s : ℂ) := ∑' p : Nat.Primes, primeAtom p s
private def remainderTerm (p : Nat.Primes) (s : ℂ) := -log (1-primeAtom p s) - primeAtom p s
def eulerRemainder (s : ℂ) := ∑' p : Nat.Primes, remainderTerm p s

lemma primeAtom_eq (p : Nat.Primes) (s : ℂ) : primeAtom p s = chi4 p * (p : ℂ)^(-s) := by
  unfold primeAtom
  by_cases h : 2 < p.val
  · rw [primeCoeff_cast p.property h]
  · have hp : p.val = 2 := le_antisymm (by omega) p.property.two_le
    change (primeCoeff p.val : ℂ) * _ = ((ZMod.χ₄ (p.val : ZMod 4) : ℤ) : ℂ) * _
    simp [hp, primeCoeff, show ZMod.χ₄ (2 : ZMod 4) = 0 by decide]

private lemma norm_atom (p : Nat.Primes) (s : ℂ) : ‖primeAtom p s‖ ≤ (p.val : ℝ)^(-s.re) := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  rw [primeAtom, norm_mul, norm_real, Real.norm_eq_abs, ← ofReal_natCast p.val,
    norm_cpow_eq_rpow_re_of_pos hp, neg_re]
  exact mul_le_of_le_one_left (by positivity) (abs_primeCoeff_le _)

private lemma atom_major {d : ℝ} (p : Nat.Primes) {s : ℂ} (hs : d ≤ s.re) :
    ‖primeAtom p s‖ ≤ (p.val : ℝ)^(-d) := (norm_atom p s).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.property.one_le) (neg_le_neg hs))

private lemma atom_major_two {d : ℝ} (hd : 0 < d) (p : Nat.Primes) :
    (p.val : ℝ)^(-d) ≤ (2 : ℝ)^(-d) :=
  Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast p.property.two_le) (by linarith)

private lemma atom_lt_one (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) : ‖primeAtom p s‖ < 1 :=
  (norm_atom p s).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt) (by linarith))

private lemma slit (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) : 1-primeAtom p s ∈ slitPlane := by
  apply Or.inl; rw [sub_re, one_re]
  linarith [re_le_norm (primeAtom p s), atom_lt_one p hs]

private lemma remainder_bound {d : ℝ} (hd : 0 < d) (p : Nat.Primes) {s : ℂ} (hs : d ≤ s.re) :
    ‖remainderTerm p s‖ ≤ ((1-(2:ℝ)^(-d))⁻¹/2) * (p.val : ℝ)^(-(2*d)) := by
  have hp : 0 ≤ (p.val : ℝ) := by positivity
  have hpow : (2:ℝ)^(-d) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq := atom_major p hs
  have hl := hq.trans (atom_major_two hd p)
  have h := norm_log_one_sub_inv_sub_self_le (hl.trans_lt hpow)
  rw [log_inv _ (slitPlane_arg_ne_pi (slit p (hd.trans_le hs)))] at h
  apply h.trans
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hq 2
  have hinv : (1-‖primeAtom p s‖)⁻¹ ≤ (1-(2:ℝ)^(-d))⁻¹ := inv_anti₀ (sub_pos.mpr hpow) (by linarith)
  calc
    _ ≤ ((p.val:ℝ)^(-d))^2 * (1-(2:ℝ)^(-d))⁻¹ / 2  := by gcongr <;> exact inv_nonneg.mpr (sub_nonneg.mpr (hl.trans hpow.le))
    _ = _ := by rw [← Real.rpow_mul_natCast hp]; norm_num; ring_nf

private lemma remainder_major_summable {d : ℝ} (hd : 1/2 < d) :
    Summable (fun p : Nat.Primes ↦ ((1-(2:ℝ)^(-d))⁻¹/2) * (p.val:ℝ)^(-(2*d))) :=
  ((Real.summable_nat_rpow.mpr (by linarith : -(2*d) < -1)).comp_injective Subtype.val_injective).mul_left _

lemma primeSeries_summable {s : ℂ} (hs : 1 < s.re) : Summable (fun p ↦ primeAtom p s) :=
  ((Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).comp_injective Subtype.val_injective).of_norm_bounded
    (fun p ↦ norm_atom p s)

private lemma remainder_summable {s : ℂ} (hs : 1/2 < s.re) : Summable (fun p ↦ remainderTerm p s) :=
  (remainder_major_summable hs).of_norm_bounded (fun p ↦ remainder_bound (by linarith) p le_rfl)


theorem eulerRemainder_analyticAt {s : ℂ} (hs : 1/2 < s.re) : AnalyticAt ℂ eulerRemainder s := by
  obtain ⟨d,hd,hds⟩ := exists_between hs
  let U := {z : ℂ | d < z.re}
  have hop : IsOpen U := isOpen_lt continuous_const continuous_re
  have hdiff (p : Nat.Primes) : DifferentiableOn ℂ (remainderTerm p) U := by
    intro z hz
    have hp : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
    have hA : DifferentiableAt ℂ (primeAtom p) z := by unfold primeAtom; fun_prop (disch := exact Or.inl hp)
    exact ((((differentiableAt_const _).sub hA).clog (slit p (by change d < z.re at hz; linarith))).neg.sub hA).differentiableWithinAt
  exact (Complex.differentiableOn_tsum_of_summable_norm (remainder_major_summable hd) hdiff hop
    (fun p z (hz : d < z.re) ↦ remainder_bound (by linarith) p hz.le)).analyticOnNhd hop s hds


theorem beta_eq_exp_primeSeries {s : ℂ} (hs : 1 < s.re) :
    chi4.LFunction s = exp (primeSeries s + eulerRemainder s) := by
  rw [DirichletCharacter.LFunction_eq_LSeries _ hs, ← DirichletCharacter.LSeries_eulerProduct_exp_log chi4 hs]
  congr 1
  rw [primeSeries, eulerRemainder, ← (primeSeries_summable hs).tsum_add (remainder_summable (by linarith))]
  apply tsum_congr; intro p; rw [remainderTerm, ← primeAtom_eq]; ring


theorem eulerRemainder_im {x : ℝ} (hx : 1/2 < x) : (eulerRemainder x).im = 0 := by
  have hreal (p : Nat.Primes) : (remainderTerm p x).im = 0 := by
    have ha : primeAtom p x = ((primeCoeff p.val * (p.val : ℝ)^(-x) : ℝ) : ℂ) := by
      rw [primeAtom, ofReal_mul, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast, ofReal_neg]
    have hp := atom_lt_one p (s := (x:ℂ)) (by simpa using (by linarith : 0 < x))
    rw [ha, norm_real, Real.norm_eq_abs] at hp
    have hpos : 0 ≤ 1-primeCoeff p.val*(p.val:ℝ)^(-x) := by linarith [(abs_lt.mp hp).2]
    rw [remainderTerm, ha, ← ofReal_one, ← ofReal_sub, ← ofReal_log hpos]; simp
  rw [eulerRemainder, ← (hasSum_im (remainder_summable (s:=(x:ℂ)) (by simpa using hx)).hasSum).tsum_eq]
  simp only [hreal, tsum_zero]

end Fujii.Landau
