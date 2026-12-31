import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Goldbach Proofs, Goldbach.SingleNGallagherMajorArcGrh,
   at 133b0fd6fb. Modularized for GI03 and changed the input on zeros
   to unit interval estimates and compact finiteness. -/

namespace GIB.Harmonic
open MeasureTheory

/-! ### Definitions -/

/-- The additive character, written exactly as in the frozen statement. -/
noncomputable def ee (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

/-- The W-smoothed prime exponential sum P(alpha) of the frozen statement. -/
noncomputable def primeSum (W : ℝ → ℝ) (N : ℕ) (α : ℝ) : ℂ :=
  Finset.sum (Finset.Icc 1 N) (fun n =>
    ((W ((n : ℝ) / (N : ℝ)) * (if Nat.Prime n then Real.log (n : ℝ) else 0) : ℝ) : ℂ) *
      ee ((n : ℝ) * α))

/-- The smooth exponential sum: sum over n of W(n/N) e(n beta). -/
noncomputable def smoothSum (W : ℝ → ℝ) (N : ℕ) (β : ℝ) : ℂ :=
  Finset.sum (Finset.Icc 1 N) (fun n => (W ((n : ℝ) / (N : ℝ)) : ℂ) * ee ((n : ℝ) * β))

/-- Character-twisted prime sum with the principal main term removed.
For a level q that is nonzero, conductor = 1 is the same as chi = 1. -/
noncomputable def charSum {q : ℕ} (χ : DirichletCharacter ℂ q) (W : ℝ → ℝ) (N : ℕ) (β : ℝ) : ℂ :=
  Finset.sum (Finset.Icc 1 N) (fun n => χ (n : ZMod q) *
    (((W ((n : ℝ) / (N : ℝ)) * (if Nat.Prime n then Real.log (n : ℝ) else 0) : ℝ) : ℂ) *
      ee ((n : ℝ) * β))) -
    (if χ.conductor = 1 then smoothSum W N β else 0)

/-- von Mangoldt weighted twisted smooth exponential sum (finite form of mangoldtSum). -/
noncomputable def mangoldtExpSum {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (W : ℝ → ℝ) (N : ℕ)
    (β : ℝ) : ℂ :=
  Finset.sum (Finset.Icc 1 N) (fun n => ψ (n : ZMod Q) *
    ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ((W ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
      ee ((n : ℝ) * β))

/-- Real part of the logarithmic weight v -> W(exp v / N) e(beta exp v). -/
noncomputable def hcos (W : ℝ → ℝ) (N : ℕ) (β : ℝ) (v : ℝ) : ℝ :=
  W (Real.exp v / (N : ℝ)) * Real.cos (2 * Real.pi * β * Real.exp v)

/-- Imaginary part of the logarithmic weight v -> W(exp v / N) e(beta exp v). -/
noncomputable def hsin (W : ℝ → ℝ) (N : ℕ) (β : ℝ) (v : ℝ) : ℝ :=
  W (Real.exp v / (N : ℝ)) * Real.sin (2 * Real.pi * β * Real.exp v)

/-- Laplace transform of the complex weight v -> W(exp v / N) e(beta exp v), i.e. the Mellin
transform of x -> W(x/N) e(beta x) at z. -/
noncomputable def LC (W : ℝ → ℝ) (N : ℕ) (β : ℝ) (z : ℂ) : ℂ :=
  GoldbachR581.laplaceTransform (hcos W N β) z +
    Complex.I * GoldbachR581.laplaceTransform (hsin W N β) z

/-- Trivial-zero sum of the explicit formula. -/
noncomputable def trivSum {Q : ℕ} (ψ : DirichletCharacter ℂ Q) (W : ℝ → ℝ) (N : ℕ) (β : ℝ) : ℂ :=
  ∑' n : ℕ, LC W N β (GoldbachR581.dirichletTrivialZero ψ n)

/-- Critical zeros with ordinate at most T in absolute value. -/
noncomputable def zeroLow {Q : ℕ} [NeZero Q] (ψ : DirichletCharacter ℂ Q) (W : ℝ → ℝ) (N : ℕ)
    (T β : ℝ) : ℂ :=
  ∑' z : ℂ, if |z.im| ≤ T then GoldbachR581.dirichletCriticalZeroTerm ψ (LC W N β) z else 0

/-- Critical zeros with ordinate larger than T in absolute value. -/
noncomputable def zeroHigh {Q : ℕ} [NeZero Q] (ψ : DirichletCharacter ℂ Q) (W : ℝ → ℝ) (N : ℕ)
    (T β : ℝ) : ℂ :=
  ∑' z : ℂ, if T < |z.im| then GoldbachR581.dirichletCriticalZeroTerm ψ (LC W N β) z else 0

end GIB.Harmonic
