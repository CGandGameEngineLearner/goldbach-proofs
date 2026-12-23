import Conjectures.CenterManuscripts.FujiiOriginalFailure.LogWeightedInversion
import Conjectures.CenterManuscripts.FujiiOriginalFailure.KernelReality

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex Filter Set MeasureTheory
namespace Fujii


def fractionalRace (a r X : ℝ) : ℝ := race (fun t ↦ (inverseKernel a r t).re) X


def higherDegreeSum (a r y : ℝ) : ℂ :=
  ∑' j : ℕ, ∑' p : Nat.Primes, logWeightedTerm a r y (p.val ^ (j+3))

private lemma primeCoeff_coe {p : ℕ} (hp : p.Prime) : (primeCoeff p : ℂ) = chi4 (p : ZMod 4) := by
  by_cases h : 2 < p
  · exact primeCoeff_cast hp h
  · have he : p = 2 := le_antisymm (by omega) hp.two_le
    subst p
    have hz : ZMod.χ₄ (2 : ZMod 4) = 0 := by decide
    change (primeCoeff 2 : ℂ) = ((ZMod.χ₄ (2 : ZMod 4) : ℤ) : ℂ)
    rw [hz]; norm_num [primeCoeff]


theorem logWeightedTerm_prime_pow (a r y : ℝ) (p : Nat.Primes) {k : ℕ} (hk : 0 < k) :
    logWeightedTerm a r y (p.val^k) =
      (primeCoeff p.val : ℂ)^k / (k : ℂ) * inverseKernel a r ((p.val : ℝ)^k / Real.exp y) := by
  rw [logWeightedTerm,signedMangoldt,ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
    ArithmeticFunction.vonMangoldt_apply_prime p.prop]
  simp only [Nat.cast_pow, map_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← primeCoeff_coe p.prop]
  have hl : (Real.log (p.val : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.prop.log_ne_zero
  have hc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

private lemma primeSquareCoeff (p : Nat.Primes) : (primeCoeff p.val : ℂ)^2 = if 2 < p.val then 1 else 0 := by
  by_cases h : 2 < p.val
  · have ho : p.val % 2 = 1 := p.prop.eq_two_or_odd.resolve_left (by omega)
    have hm : p.val % 4 = 1 ∨ p.val % 4 = 3 := by omega
    rcases hm with hm | hm
    · simp [primeCoeff,p.prop,h,ZMod.χ₄_nat_one_mod_four hm]
    · simp [primeCoeff,p.prop,h,ZMod.χ₄_nat_three_mod_four hm]
  · simp [primeCoeff,h]

private lemma primeDegreeOne {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (y : ℝ) :
    (∑' p : Nat.Primes, logWeightedTerm a r y (p.val^1)) = (fractionalRace a r (Real.exp y) : ℂ) := by
  let f := fun n : ℕ ↦ ((primeCoeff n * (inverseKernel a r (n/Real.exp y)).re : ℝ) : ℂ)
  have hs : Function.support f ⊆ {n : ℕ | n.Prime} := by
    intro n hn; by_contra h
    change ¬n.Prime at h
    exact hn (by simp [f,primeCoeff,h])
  change _ = ((∑' n : ℕ, primeCoeff n * (inverseKernel a r (n/Real.exp y)).re : ℝ) : ℂ)
  rw [Complex.ofReal_tsum]
  apply Eq.trans _ (tsum_subtype_eq_of_support_subset hs)
  apply tsum_congr
  intro p
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
  rw [logWeightedTerm_prime_pow a r y p (by norm_num : 0 < 1)]
  simp [f,ofReal_re_inverseKernel ha hr (div_pos hp (Real.exp_pos y))]

private lemma primeDegreeTwo (a r y : ℝ) : (∑' p : Nat.Primes, logWeightedTerm a r y (p.val^2)) =
    (∑' p : ℕ, if p.Prime ∧ 2 < p then inverseKernel a r ((p : ℝ)^2 / Real.exp y) else 0) / 2 := by
  let f := fun p : ℕ ↦ if p.Prime ∧ 2 < p then inverseKernel a r ((p:ℝ)^2 / Real.exp y) else 0
  have hs : Function.support f ⊆ {n : ℕ | n.Prime} := by
    intro n hn; by_contra h
    change ¬n.Prime at h
    exact hn (by simp [f,h])
  change _ = (∑' p : ℕ, f p) / 2
  rw [← tsum_subtype_eq_of_support_subset hs, div_eq_mul_inv, ← tsum_mul_right]
  apply tsum_congr; intro p
  rw [logWeightedTerm_prime_pow a r y p (by norm_num : 0 < 2),primeSquareCoeff]
  by_cases h : 2 < p.val <;> simp [f,p.prop,h,div_eq_mul_inv,mul_comm]

set_option maxHeartbeats 800000 in

theorem fractionalPrimePower_decomposition {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (y : ℝ) :
    (∫ u in Ioi 0, VerticalIntegral' (shiftedIntegrand a r u y) 2) =
      (fractionalRace a r (Real.exp y) : ℂ) +
      (∑' p : ℕ, if p.Prime ∧ 2 < p then inverseKernel a r ((p : ℝ)^2 / Real.exp y) else 0) / 2 +
      higherDegreeSum a r y := by
  let f := logWeightedTerm a r y
  have hf : Summable f := (logWeighted_hasSum ha hr y).summable
  have hsupport : Function.support f ⊆ {n : ℕ | IsPrimePow n} := by
    intro n hn; by_contra h
    exact hn (by simp [f,logWeightedTerm,signedMangoldt,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h])
  let g := fun (p : Nat.Primes) (j : ℕ) ↦ f (p.val ^ (j+1))
  have hjoint : Summable (Function.uncurry g) := by
    change Summable (f ∘ Subtype.val ∘ Nat.Primes.prodNatEquiv)
    exact hf.comp_injective (Subtype.val_injective.comp Nat.Primes.prodNatEquiv.injective)
  have hdegree : Summable (fun j ↦ ∑' p : Nat.Primes, g p j) := hjoint.prod_symm.prod
  calc
    _ = ∑' n, f n := (logWeighted_hasSum ha hr y).tsum_eq.symm
    _ = ∑' (p : Nat.Primes) (j : ℕ), g p j := tsum_eq_tsum_primes_of_support_subset_prime_powers hf hsupport
    _ = ∑' (j : ℕ) (p : Nat.Primes), g p j := (Summable.tsum_comm hjoint).symm
    _ = (∑ j ∈ Finset.range 2, ∑' p, g p j) + (∑' j, ∑' p, g p (j+2)) :=
      (hdegree.sum_add_tsum_nat_add 2).symm
    _ = _ := by
      have hfirst : (∑' p, g p 0) = (fractionalRace a r (Real.exp y) : ℂ) := primeDegreeOne ha hr y
      have hsecond : (∑' p, g p 1) =
          (∑' p : ℕ, if p.Prime ∧ 2 < p then inverseKernel a r ((p:ℝ)^2 / Real.exp y) else 0) / 2 :=
        primeDegreeTwo a r y
      have htail : (∑' j, ∑' p, g p (j+2)) = higherDegreeSum a r y := rfl
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hfirst, hsecond, htail]

end Fujii
