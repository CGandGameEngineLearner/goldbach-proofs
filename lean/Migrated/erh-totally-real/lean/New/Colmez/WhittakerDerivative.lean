import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The derivative at `s = 0` of the local Whittaker function at an inert place

At an unramified finite place the local Whittaker integral of the Eisenstein section of the
binary form `E_w j` is (`IsUnramified.integral_whittaker_eq_euler`, `m = 1`)

`W_a(s) = (1 - η(ϖ) q^{-(s+1)}) ∑_{k ≤ N} (η(ϖ) q^{-s})^k`,  `N = ord_w(a)`,

an entire function of `s` (the integral converges for `Re s > 0`).  At an **inert** place
(`η(ϖ) = -1`) and for `N` odd it vanishes at `s = 0` (`whittakerInert_zero`) and

`W_a'(0) = (1 + q⁻¹) · (N + 1)/2 · log q`   (`hasDerivAt_whittakerInert`).

This is the local term of the derivative of the Eisenstein series at an inert place
(Yuan–Zhang §7.1 "Decomposition of non-constant part"; YZZ Proposition 6.10): the factor
`(N + 1)/2` is the intersection multiplicity on the arithmetic side.
-/

noncomputable section

namespace ERH.Colmez

open Complex Finset

/-- The local Whittaker function at an inert place, `N = 2 j + 1`:
`s ↦ (1 + q^{-(s+1)}) ∑_{k ≤ N} (-q^{-s})^k`, with `q^{-z} = exp(-z log q)`. -/
def whittakerInert (q : ℝ) (j : ℕ) (s : ℂ) : ℂ :=
  (1 + cexp (-((s + 1) * Real.log q))) *
    ∑ k ∈ range (2 * j + 2), (-cexp (-(s * Real.log q))) ^ k

lemma sum_neg_one_pow_even (j : ℕ) : ∑ k ∈ range (2 * j + 2), (-1 : ℂ) ^ k = 0 := by
  induction j with
  | zero => simp [sum_range_succ]
  | succ j ih =>
    rw [show 2 * (j + 1) + 2 = 2 * j + 2 + 1 + 1 from by ring, sum_range_succ, sum_range_succ,
      ih, pow_succ (-1 : ℂ) (2 * j + 2)]
    ring

lemma sum_mul_neg_one_pow (j : ℕ) :
    ∑ k ∈ range (2 * j + 2), (k : ℂ) * (-1 : ℂ) ^ (k - 1) = (j : ℂ) + 1 := by
  induction j with
  | zero => simp [sum_range_succ]
  | succ j ih =>
    rw [show 2 * (j + 1) + 2 = 2 * j + 2 + 1 + 1 from by ring, sum_range_succ, sum_range_succ,
      ih, show 2 * j + 2 - 1 = 2 * j + 1 from by omega,
      show 2 * j + 2 + 1 - 1 = 2 * j + 2 from by omega,
      Odd.neg_one_pow ⟨j, rfl⟩, Even.neg_one_pow ⟨j + 1, by ring⟩]
    push_cast
    ring

/-- The Whittaker function at an inert place vanishes at `s = 0` when `ord a` is odd. -/
theorem whittakerInert_zero (q : ℝ) (j : ℕ) : whittakerInert q j 0 = 0 := by
  unfold whittakerInert
  rw [zero_mul, neg_zero, Complex.exp_zero, sum_neg_one_pow_even, mul_zero]

/-- **The derivative of the local Whittaker function at an inert place**, `ord a = 2 j + 1`:
`W_a'(0) = (1 + q⁻¹) (j + 1) log q`. -/
theorem hasDerivAt_whittakerInert (q : ℝ) (hq : 0 < q) (j : ℕ) :
    HasDerivAt (whittakerInert q j) ((1 + (q : ℂ)⁻¹) * ((j : ℂ) + 1) * Real.log q) 0 := by
  set L : ℂ := (Real.log q : ℂ) with hL
  have hu : HasDerivAt (fun s : ℂ ↦ -cexp (-(s * L))) L 0 := by
    have h1 : HasDerivAt (fun s : ℂ ↦ -(s * L)) (-(1 * L)) 0 :=
      ((hasDerivAt_id (0 : ℂ)).mul_const L).neg
    have h2 := h1.cexp.neg
    convert h2 using 1
    simp
  have hS : HasDerivAt (fun s : ℂ ↦ ∑ k ∈ range (2 * j + 2), (-cexp (-(s * L))) ^ k)
      (∑ k ∈ range (2 * j + 2), (k : ℂ) * (-cexp (-((0 : ℂ) * L))) ^ (k - 1) * L) 0 :=
    HasDerivAt.fun_sum fun k _ ↦ hu.fun_pow k
  have hA : HasDerivAt (fun s : ℂ ↦ 1 + cexp (-((s + 1) * L)))
      (cexp (-(((0 : ℂ) + 1) * L)) * -(1 * L)) 0 :=
    ((((hasDerivAt_id (0 : ℂ)).add_const 1).mul_const L).neg.cexp).const_add 1
  have hW := hA.mul hS
  have hS0 : ∑ k ∈ range (2 * j + 2), (-cexp (-((0 : ℂ) * L))) ^ k = 0 := by
    rw [zero_mul, neg_zero, Complex.exp_zero, sum_neg_one_pow_even]
  have hS' : ∑ k ∈ range (2 * j + 2), (k : ℂ) * (-cexp (-((0 : ℂ) * L))) ^ (k - 1) * L =
      ((j : ℂ) + 1) * L := by
    rw [zero_mul, neg_zero, Complex.exp_zero, ← sum_mul, sum_mul_neg_one_pow]
  have hA0 : 1 + cexp (-(((0 : ℂ) + 1) * L)) = 1 + (q : ℂ)⁻¹ := by
    rw [zero_add, one_mul, Complex.exp_neg, hL, ← Complex.ofReal_exp, Real.exp_log hq]
  rw [hS0, hS', hA0] at hW
  unfold whittakerInert
  convert hW using 1
  ring

end ERH.Colmez
