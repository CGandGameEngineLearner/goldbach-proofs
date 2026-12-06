import Main
import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift

/-!
# GRH-discharged large-shift Mobius cancellation

`Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift` proves

  `sum over primes p <= x of mu (p + h) = o (pi x)` uniformly for `x <= h <= 2 * x`

**under the hypothesis** that primitive Dirichlet L-functions have no zeros with real part
larger than some fixed `Theta < 1`. The repository ships an unconditional proof of the
Generalized Riemann Hypothesis in `Main` (`PrimitiveDirichletLZerosOnLine`), so that
hypothesis can be discharged at `Theta = 1 / 2`. The main theorem of this module is the
resulting hypothesis-free form.

This is a tool module: it adds no new mathematics, it only removes a hypothesis that other
proofs would otherwise have to carry. Downstream files can bring this module into scope with a
single header line and then cite `Conjectures.Goldbach.MoebiusShiftedPrimesLargeShiftGrh`
directly.

Copyright (c) 2026 Goldbach research agents. Released under Apache 2.0.
-/

namespace Conjectures.Goldbach.MoebiusShiftedPrimesLargeShiftGrh_aux

/-- The zero-free-region input consumed by `MoebiusShiftedPrimesLargeShift`, at
`Theta = 1 / 2`, discharged by the unconditional GRH in `Main`. -/
theorem zeroFreeHalf :
    ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (z : ℂ),
      χ.IsPrimitive → 0 < z.re → z.re < 1 →
        DirichletCharacter.LFunction χ z = 0 → z.re ≤ (1 / 2 : ℝ) := by
  intro Q _inst χ z hχ hz0 hz1 hz
  exact (LFunction_eq_zero_re_of_isPrimitive Q χ hχ z hz0 hz1 hz).le

end Conjectures.Goldbach.MoebiusShiftedPrimesLargeShiftGrh_aux

/-- **Large-shift Mobius cancellation without a zero-free-region hypothesis.**
For every `eps > 0` there is `x_0` such that for all `x >= x_0` and all shifts
`x <= h <= 2 * x`, the Mobius sum over shifted primes is at most `eps * pi x`. -/
theorem Conjectures.Goldbach.MoebiusShiftedPrimesLargeShiftGrh :
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ h : ℕ, x ≤ h → h ≤ 2 * x →
      |∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime,
        (ArithmeticFunction.moebius (p + h) : ℝ)|
        ≤ ε * (((Finset.Icc 1 x).filter Nat.Prime).card : ℝ) := by
  intro ε hε
  obtain ⟨x₀, hx₀⟩ :=
    Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift (1 / 2) (by norm_num) (by norm_num)
      Conjectures.Goldbach.MoebiusShiftedPrimesLargeShiftGrh_aux.zeroFreeHalf
      ε hε
  exact ⟨x₀, fun x hx h hh₁ hh₂ => hx₀ x hx h hh₁ hh₂⟩
