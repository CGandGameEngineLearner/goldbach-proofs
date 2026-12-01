import Lib.GroupScheme.Tate.PoincareDefect
import Lib.GroupScheme.Tate.AdjointLimit
import Mathlib

/-!
# The adjoint comparison for the finite-order limit endomorphism

Let `K` be a field with an ultrametric norm and `σ` a finite set of variables. A power series is
*integral* if all its coefficients have norm `≤ 1`.

This file is the assembly of `Tate.PoincareDefect.norm_coeff_adjoint_le` and
`Tate.AdjointLimit.norm_coeff_subst_limit_iter_sub_le`: the adjoint comparison for the
finite-order limit endomorphism `ε = lim [b]^(q^n)` from the integral unit
`Wu = P(x, [b] y) / P([b̄] x, y)` of ONE element `b` of the order. This is hypothesis `hg` of
`Tate.UnitCouplingOfPoincare.isLeastDegUnit_of_poincare` and of
`Tate.LogDerivativeUnit.isLeastDegUnit_logDerivative`, with `E = Sεy`, `ζc = ζy ^ p ^ c`.

## Main results

* `norm_coeff_hy_subst_limit_sub_le`: let `P(x, y)` be symmetric with `P(x, 0) = 1`, let `Sb`,
  `Sb'` be the series of an endomorphism and of its adjoint, with the integral unit
  `Wu(x, y) = P(x, Sb(y)) / P(Sb'(x), y)`, and let `v` be an integral eigenvector of the Jacobian
  of `Sb'` with the eigenvalue `u₀`, `‖u₀‖ ≤ 1`. If the iterates `Sb^(q^n)` tend coefficientwise
  to `E` and the powers `u₀^(q^n)` tend to `ζc`, then `h ∘ E − ζc·h` is integral for
  `h = hy P v`.
-/

open MvPowerSeries

open Tate.PartialEvaluation Tate.FormalInverse Tate.LimitEndomorphism Tate.PoincareDefect

namespace Tate.AdjointComparison

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {σ : Type*} [Fintype σ]
  [DecidableEq σ] {P : MvPowerSeries (σ ⊕ σ) K}

/-- **The adjoint comparison for the limit endomorphism, from the unit of one element.** Let
`P(x, y)` be symmetric with `P(x, 0) = 1`, let `Sb`, `Sb'` be families without constant terms,
`Sb` integral, and let `Wu(x, y) = P(x, Sb(y)) / P(Sb'(x), y)` be integral. Let `v` be an
eigenvector of the Jacobian of `Sb'` with the eigenvalue `u₀`, with `‖v z‖ ≤ 1` and `‖u₀‖ ≤ 1`.
If the iterates `Sb^(q^n)` tend coefficientwise to an integral family `E` with constant terms
zero (congruence up to `c ^ N` below every degree, `0 ≤ c < 1`) and the powers `u₀^(q^n)` tend
to `ζc`, then `h ∘ E − ζc·h` is integral for `h = hy P v`. -/
theorem norm_coeff_hy_subst_limit_sub_le (hPsym : swap P = P)
    (hP0 : ∀ a : σ →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0)
    {Sb Sb' : σ → MvPowerSeries σ K} (hSb0 : ∀ i, constantCoeff (Sb i) = 0)
    (hSb'0 : ∀ i, constantCoeff (Sb' i) = 0) {Wu : MvPowerSeries (σ ⊕ σ) K}
    (hW : Wu * P.subst (Sum.elim (fun x ↦ rename Sum.inl (Sb' x)) fun y ↦ X (Sum.inr y)) =
      P.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Sb y)))
    {v : σ → K} {u₀ : K} (hv : Matrix.mulVec (jac Sb') v = u₀ • v)
    (hWu : ∀ e, ‖coeff e Wu‖ ≤ 1) (hv1 : ∀ z, ‖v z‖ ≤ 1)
    (hSbint : ∀ i a, ‖coeff a (Sb i)‖ ≤ 1) (hu₀ : ‖u₀‖ ≤ 1) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c < 1) (q : ℕ) {E : σ → MvPowerSeries σ K} (hEint : ∀ i a, ‖coeff a (E i)‖ ≤ 1)
    (hE0 : ∀ i, constantCoeff (E i) = 0)
    (hlim : ∀ N m, ∃ n₀, ∀ n ≥ n₀, ∀ i, CongrBelow (c ^ N) m (E i) (iter Sb (q ^ n) i))
    {ζc : K} (hu : ∀ N, ∃ n₀, ∀ n ≥ n₀, ‖ζc - u₀ ^ q ^ n‖ ≤ c ^ N) (a : σ →₀ ℕ) :
    ‖coeff a ((hy P v).subst E - C ζc * hy P v)‖ ≤ 1 :=
  Tate.AdjointLimit.norm_coeff_subst_limit_iter_sub_le hc0 hc1 q hSbint hSb0 hu₀
    (norm_coeff_adjoint_le hPsym hP0 hSb0 hSb'0 hW hv hWu hv1) hEint hE0 hlim hu a

end Tate.AdjointComparison
