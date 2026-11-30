import Lib.GroupScheme.Tate.FormalInverse
import Mathlib

/-!
# The linear part of a series intertwined with a rescaling by an exponential

The linear part of the series of multiplication by `p` in a formal chart is `p`, from the
exponential; supplies `hSplin` of `Tate.UnitCouplingOfPoincare` from a cubical frame's
`exists_mulSeries`.

Let `Xe` and `Sp` be families of power series with zero constant terms, in the variables indexed
by a finite type `ι`, over a field `K`. If `Xe` intertwines `Sp` with the rescaling of the
variables by weights `w`, that is `(Sp i).subst Xe = rescale w (Xe i)`, then the Jacobians satisfy
`jac Sp * jac Xe = jac Xe * Matrix.diagonal w`. When all weights are equal to `c` and the Jacobian
of `Xe` is invertible, the linear part of `Sp` is `c` times the identity.

## Main results

* `jac_rescale`: the Jacobian of the family `rescale w (Xe i)` is `jac Xe * Matrix.diagonal w`.
* `jac_of_subst_eq_rescale`: `jac Sp * jac Xe = jac Xe * Matrix.diagonal w`.
* `jac_of_subst_eq_rescale_const`: `jac Sp = c • 1` for the constant weight `c`.
* `coeff_single_of_subst_eq_rescale`: the coefficient of `X j` in `Sp i` is `c` if `j = i` and
  `0` otherwise.
-/

open MvPowerSeries Tate.FormalInverse

namespace Tate.MulSeriesJacobian

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Jacobian of a family rescaled by weights `w` is the Jacobian of the family multiplied on
the right by the diagonal matrix of the weights. -/
theorem jac_rescale (Xe : ι → MvPowerSeries ι K) (w : ι → K) :
    jac (fun i ↦ rescale w (Xe i)) = jac Xe * Matrix.diagonal w := by
  ext i j
  rw [Matrix.mul_diagonal, jac_apply, jac_apply, coeff_rescale,
    Finsupp.prod_single_index (h := fun s m ↦ w s ^ m) (pow_zero _), pow_one, mul_comm]

/-- If the family `Xe` intertwines the family `Sp` with the rescaling of the variables by the
weights `w`, then `jac Sp * jac Xe = jac Xe * Matrix.diagonal w`. -/
theorem jac_of_subst_eq_rescale {Xe Sp : ι → MvPowerSeries ι K}
    (hXe0 : ∀ i, constantCoeff (Xe i) = 0) (hSp0 : ∀ i, constantCoeff (Sp i) = 0) {w : ι → K}
    (hXw : ∀ i, (Sp i).subst Xe = rescale w (Xe i)) :
    jac Sp * jac Xe = jac Xe * Matrix.diagonal w := by
  rw [← jac_subst hSp0 hXe0, ← jac_rescale]
  exact congrArg jac (funext hXw)

/-- If the family `Xe`, with invertible Jacobian, intertwines the family `Sp` with the
multiplication of the variables by `c`, then the Jacobian of `Sp` is `c` times the identity. -/
theorem jac_of_subst_eq_rescale_const {Xe Sp : ι → MvPowerSeries ι K}
    (hXe0 : ∀ i, constantCoeff (Xe i) = 0) (hSp0 : ∀ i, constantCoeff (Sp i) = 0) {c : K}
    (hX : ∀ i, (Sp i).subst Xe = rescale (fun _ : ι ↦ c) (Xe i))
    (hdet : IsUnit (jac Xe).det) : jac Sp = c • (1 : Matrix ι ι K) := by
  have h := jac_of_subst_eq_rescale hXe0 hSp0 hX
  calc jac Sp = jac Sp * jac Xe * (jac Xe)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = c • (1 : Matrix ι ι K) := by
        rw [h, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
          Matrix.mul_nonsing_inv _ hdet]

/-- If the family `Xe`, with invertible Jacobian, intertwines the family `Sp` with the
multiplication of the variables by `c`, then the linear part of `Sp` is `c` times the identity:
the coefficient of `X j` in `Sp i` is `c` if `j = i` and `0` otherwise. -/
theorem coeff_single_of_subst_eq_rescale {Xe Sp : ι → MvPowerSeries ι K}
    (hXe0 : ∀ i, constantCoeff (Xe i) = 0) (hSp0 : ∀ i, constantCoeff (Sp i) = 0) {c : K}
    (hX : ∀ i, (Sp i).subst Xe = rescale (fun _ : ι ↦ c) (Xe i))
    (hdet : IsUnit (jac Xe).det) (i j : ι) :
    coeff (Finsupp.single j 1) (Sp i) = if j = i then c else 0 := by
  rw [← jac_apply, jac_of_subst_eq_rescale_const hXe0 hSp0 hX hdet, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp only [eq_comm]

end Tate.MulSeriesJacobian
