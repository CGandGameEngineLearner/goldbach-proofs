import Mathlib
import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band33
import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Algebra

/-!
A refutation at r = 5.

Joseph M. Shunia, *Infinitely many Williams numbers*, Hexagon 2612.04961v2,
§6.9 (https://hexagonmath.org/pdf/2612.04961v2) suggests the fifth-root argument.
The existence proof adapts Mikhail Ivanov's MIT-licensed analytic number theory
(https://doi.org/10.5281/zenodo.25456332) via Conjectures.ArxivProblems.HoweOrderTwo
at commit 1f412fae2dfa930d84eb4d88c7bf314fe8da1b1c.

In the construction we impose the class 37 mod 80, use fourth powers in
the cancellation step, and select the free factors in a common class mod 60
to preserve the required progression. The last step uses Frobenius in the
quotient by each prime divisor. No field or cancellation assumption on the
original polynomial quotient is needed.
-/

theorem Conjectures.Cuts.Refute8631efd33cb77313e6ee6551 : ¬ (by
  classical
  exact
    ∀ n r : ℕ, 1 < n → 0 < r → Nat.Coprime n r →
      let X : Polynomial (ZMod n) := Polynomial.X
      let f := Ideal.Quotient.mk (Ideal.span ({X^r - 1} : Set (Polynomial (ZMod n))))
      f ((X-1)^n) = f (X^n-1) →
      Nat.Prime n ∨ (n : ZMod r)^2 = 1) := by
  intro h
  obtain ⟨n, a, h1, _, ha, _, _, w⟩ := FiveCycle.Variants.full_with_large_prime_divisor 1
  have hn : 1 < n := h1.trans ha
  have h5 : n % 5 = 2 := w.residues.2.2.1
  have hc : n.Coprime 5 := by
    apply Nat.Coprime.symm
    exact (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr (by omega)
  have he : (n : ZMod 5) = ((2 : ℕ) : ZMod 5) :=
    (ZMod.natCast_eq_natCast_iff n 2 5).mpr h5
  rcases h n 5 hn (by decide) hc (FiveCycle.polynomial hn.le w) with hp | heq
  · exact w.not_prime hp
  · rw [he] at heq
    exact (by decide : ((2 : ℕ) : ZMod 5)^2 ≠ 1) heq
