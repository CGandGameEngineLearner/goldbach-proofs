import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.MellinTransform
import Mathlib.Tactic

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace Fujii

def chi4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

def RH4 : Prop := ∀ s : ℂ, 0 < s.re → s.re < 1 → chi4.LFunction s = 0 → s.re = 1 / 2


def primeCoeff (n : ℕ) : ℝ :=
  if n.Prime ∧ 2 < n then (ZMod.χ₄ (n : ZMod 4) : ℤ) else 0

theorem primeCoeff_cast {n : ℕ} (hn : n.Prime) (h2 : 2 < n) :
    (primeCoeff n : ℂ) = chi4 (n : ZMod 4) := by simp [primeCoeff, hn, h2, chi4]

theorem abs_primeCoeff_le (n : ℕ) : |primeCoeff n| ≤ 1 := by
  unfold primeCoeff
  split_ifs with h
  · rw [ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> norm_num
  · norm_num


def race (K : ℝ → ℝ) (X : ℝ) : ℝ := ∑' n : ℕ, primeCoeff n * K (n / X)

def expKernel (a t : ℝ) : ℝ := Real.exp (-(t ^ a))

def expRace (a X : ℝ) : ℝ := race (expKernel a) X


def orderOne (x : ℝ) : ℝ := ∑' n : ℕ, -primeCoeff n * Real.exp (-x * n)

theorem orderOne_eq (x : ℝ) : orderOne x = -expRace 1 (1 / x) := by
  simp only [orderOne, expRace, race, expKernel, Real.rpow_one, div_div_eq_mul_div, div_one,
    neg_mul, tsum_neg, mul_comm (x : ℝ)]


def CompletelyMonotone (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ioi 0) ∧ ∀ j : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ (-1 : ℝ) ^ j * iteratedDeriv j f x

end Fujii
