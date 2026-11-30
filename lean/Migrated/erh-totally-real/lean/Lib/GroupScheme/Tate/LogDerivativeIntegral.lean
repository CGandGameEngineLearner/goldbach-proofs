import Lib.GroupScheme.Tate.LogDerivativeUnitOfCube
import Mathlib

/-!
# Integrality of the scaled logarithmic derivative when `hy` is integral

The easy companion of
`Tate.LogDerivativeUnitOfCube.isLeastDegUnit_logDerivative_of_cubicalFrame`. When the series
`Tate.PoincareDefect.hy P v` (the logarithmic derivative of the frame, in the formal parameters)
is already integral, the scaled logarithmic derivative
`c' · (Lg j − Lg j (0))(tL · Z)` is integral for every `c'` of norm `≤ 1`. This happens when the
limit endomorphism of the conjugate factor is `0`: then the adjoint comparison reads
`hy(0) − ζ · hy` integral, with `ζ` of norm one, and `hy(0) = 0`.

## Main results

* `norm_coeff_le_one_of_subst_zero`: a series `h` without constant term such that
  `h(0) − ζ · h` is integral, `‖ζ‖ = 1`, is integral.
* `norm_coeff_logDerivative_le_one`: the integrality of the scaled logarithmic derivative for
  an explicit Poincaré series `P` with `hy P v` integral.
* `norm_coeff_logDerivative_le_one_of_cubicalFrame`: the same for a cubical frame, the
  integrality of `hy` being asked for every Poincaré series of the frame.
* `norm_coeff_logDerivative_le_one_of_zero_endomorphism`: the same with the adjoint comparison
  for the zero endomorphism in place of the integrality of `hy`.
-/

open MvPowerSeries Matrix

open Tate.FormalInverse Tate.MarkedParameters Tate.Evaluation Tate.ParamsJacobian Tate.PartialEvaluation
  Tate.RescaleSubst Tate.LogDerivativeUnitOfCube

namespace Tate.LogDerivativeIntegral

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [IsUltrametricDist K] [DecidableEq ι] in
/-- A series `h` without constant term such that `h(0) − ζ · h` is integral, with `ζ` of norm
one, is integral: `h(0)` is the constant term of `h`, which is `0`. -/
theorem norm_coeff_le_one_of_subst_zero {h : MvPowerSeries ι K} (h0 : constantCoeff h = 0)
    {ζ : K} (hζ : ‖ζ‖ = 1)
    (hg : ∀ a, ‖coeff a (h.subst (fun _ : ι ↦ (0 : MvPowerSeries ι K)) - C ζ * h)‖ ≤ 1) :
    ∀ a, ‖coeff a h‖ ≤ 1 := by
  intro a
  have hsub : coeff a (h.subst (fun _ : ι ↦ (0 : MvPowerSeries ι K))) = 0 := by
    rw [coeff_subst_eq_sum (fun _ ↦ map_zero _)]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rcases eq_or_ne e 0 with rfl | he
    · rw [coeff_zero_eq_constantCoeff_apply, h0, zero_mul]
    · obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.mpr he
      have hprod : (e.prod fun _ k ↦ (0 : MvPowerSeries ι K) ^ k) = 0 :=
        Finset.prod_eq_zero ht (zero_pow (Finsupp.mem_support_iff.mp ht))
      rw [hprod, map_zero, mul_zero]
  have h1 := hg a
  rwa [map_sub, hsub, zero_sub, norm_neg, coeff_C_mul, norm_mul, hζ, one_mul] at h1

/-- **Integrality of the scaled logarithmic derivative.** Let `U` be a frame in the Lie variables
with the Poincaré series `Kp` and the logarithmic derivatives `Lg`, let `Xe` be the formal
parameters as series in the Lie variables, with `Xe(tL · Z)` integral, and let `P` be the
Poincaré function in formal parameters, `P(Xe(x), Xe(y)) = Kp(x, y)`. If the series `hy P v` is
integral, where `v` is the column `j` of the Jacobian of `Xe`, then the series
`c' · (Lg j − Lg j (0))(tL · Z)` is integral for every `c'` of norm `≤ 1`. -/
theorem norm_coeff_logDerivative_le_one {U : MvPowerSeries ι K} (hU : constantCoeff U ≠ 0)
    {Kp : MvPowerSeries (ι ⊕ ι) K}
    (hK : Kp * (rename Sum.inl U * rename Sum.inr U) =
      C (constantCoeff U) * U.subst fun τ ↦ (X (Sum.inl τ) + X (Sum.inr τ)))
    {Lg : ι → MvPowerSeries ι K} (hLg : ∀ j, Lg j * U = pderiv j U)
    {Xe : ι → MvPowerSeries ι K} (hXe0 : ∀ i, constantCoeff (Xe i) = 0)
    {P : MvPowerSeries (ι ⊕ ι) K}
    (hPK : P.subst (Sum.elim (fun x ↦ rename Sum.inl (Xe x)) fun y ↦ rename Sum.inr (Xe y)) =
      Kp)
    {tL : ι → K} (hXt : ∀ i a, ‖coeff a (rescale tL (Xe i))‖ ≤ 1)
    {c' : K} (hc' : ‖c'‖ ≤ 1) (j : ι) {v : ι → K} (hcol : ∀ i, v i = jac Xe i j)
    (hint : ∀ a, ‖coeff a (PoincareDefect.hy P v)‖ ≤ 1) :
    ∀ a, ‖coeff a (C c' * rescale tL (Lg j - C (constantCoeff (Lg j))))‖ ≤ 1 := by
  intro a
  have hv : v = fun i ↦ jac Xe i j := funext hcol
  rw [LogDerivativeLink.scaled_logDerivative_eq hU hK hLg hXe0 hPK tL c' j, ← hv,
    rescale_subst tL (hasSubst_of_constantCoeff_zero hXe0), coeff_C_mul, norm_mul]
  exact (mul_le_mul hc' (norm_coeff_subst_le' hint hXt
    (fun i ↦ LieVariableBridge.constantCoeff_rescale_eq_zero tL (hXe0 i)) a) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

/-- **Integrality of the scaled logarithmic derivative of a cubical frame.** Let `(θ, Xe)` be a
cubical frame over the unit ball `R` of `K`, `Sp` the series of multiplication by `p` in the
parameters, with `Xe(tL · Z)` integral, and `Lg` the logarithmic derivatives of `θ`. If for
every Poincaré series `P` of the frame (`IsPoincare`) the series `hy P v` is integral, where `v`
is the column `j` of the Jacobian of `Xe`, then the series `c' · (Lg j − Lg j (0))(tL · Z)` is
integral for every `c'` of norm `≤ 1`. -/
theorem norm_coeff_logDerivative_le_one_of_cubicalFrame [CharZero K] {p : ℕ}
    {R : Subring K} (hR : ∀ a : K, a ∈ R ↔ ‖a‖ ≤ 1)
    {θ : MvPowerSeries ι K} {Xe : ι → MvPowerSeries ι K} (H : Cubical.CubicalFrame R θ Xe)
    {Sp : ι → MvPowerSeries ι K} (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hXp : ∀ i, (Sp i).subst Xe = rescale (fun _ : ι ↦ (p : K)) (Xe i))
    {tL : ι → K} (hXt : ∀ i a, ‖coeff a (rescale tL (Xe i))‖ ≤ 1)
    {c' : K} (hc' : ‖c'‖ ≤ 1)
    {Lg : ι → MvPowerSeries ι K} (hLg : ∀ j, Lg j * θ = pderiv j θ) (j : ι)
    (hint : ∀ P Vu : MvPowerSeries (ι ⊕ ι) K, IsPoincare p θ Xe Sp P Vu →
      ∀ a, ‖coeff a (PoincareDefect.hy P fun z ↦ jac Xe z j)‖ ≤ 1) :
    ∀ a, ‖coeff a (C c' * rescale tL (Lg j - C (constantCoeff (Lg j))))‖ ≤ 1 := by
  have hSpX : ∀ τ, (Xe τ).subst (fun τ' ↦ (p : K) • (X τ' : MvPowerSeries ι K)) =
      (Sp τ).subst Xe := fun τ ↦ by
    rw [hXp τ, rescale_eq_subst]
    rfl
  obtain ⟨P, Vu, h1, h2, h3, h4, h5⟩ := H.exists_poincareSeries p Sp hSp0 hSpX
  have hPoin : IsPoincare p θ Xe Sp P Vu := ⟨h1, h2, h3, h4, fun e ↦ (hR _).1 (h5 e)⟩
  have hU : constantCoeff θ ≠ 0 := by
    rw [H.theta_one]
    exact one_ne_zero
  have hK : P.subst (Sum.elim (fun x ↦ rename Sum.inl (Xe x)) fun y ↦ rename Sum.inr (Xe y)) *
      (rename Sum.inl θ * rename Sum.inr θ) =
      C (constantCoeff θ) * θ.subst fun τ ↦ (X (Sum.inl τ) + X (Sum.inr τ)) := by
    rw [H.theta_one, map_one, one_mul]
    exact h1
  exact norm_coeff_logDerivative_le_one hU hK hLg H.x_zero rfl hXt hc' j (fun _ ↦ rfl)
    (hint P Vu hPoin)

/-- **Integrality of the scaled logarithmic derivative when the limit endomorphism is zero.**
The statement of `norm_coeff_logDerivative_le_one_of_cubicalFrame` with the integrality of
`hy P v` replaced by the adjoint comparison for the zero endomorphism: for every Poincaré series
`P` of the frame, the series `hy(0) − ζ · hy` is integral, with `ζ` of norm one. This is the
hypothesis `hg` of
`Tate.LogDerivativeUnitOfCube.isLeastDegUnit_logDerivative_of_cubicalFrame` for the endomorphism
`Sεy = 0`. -/
theorem norm_coeff_logDerivative_le_one_of_zero_endomorphism [CharZero K] {p : ℕ}
    {R : Subring K} (hR : ∀ a : K, a ∈ R ↔ ‖a‖ ≤ 1)
    {θ : MvPowerSeries ι K} {Xe : ι → MvPowerSeries ι K} (H : Cubical.CubicalFrame R θ Xe)
    {Sp : ι → MvPowerSeries ι K} (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hXp : ∀ i, (Sp i).subst Xe = rescale (fun _ : ι ↦ (p : K)) (Xe i))
    {tL : ι → K} (hXt : ∀ i a, ‖coeff a (rescale tL (Xe i))‖ ≤ 1)
    {c' : K} (hc' : ‖c'‖ ≤ 1)
    {Lg : ι → MvPowerSeries ι K} (hLg : ∀ j, Lg j * θ = pderiv j θ) (j : ι)
    {ζ : K} (hζ : ‖ζ‖ = 1)
    (hg : ∀ P Vu : MvPowerSeries (ι ⊕ ι) K, IsPoincare p θ Xe Sp P Vu →
      ∀ a, ‖coeff a ((PoincareDefect.hy P fun z ↦ jac Xe z j).subst
          (fun _ : ι ↦ (0 : MvPowerSeries ι K)) -
        C ζ * PoincareDefect.hy P fun z ↦ jac Xe z j)‖ ≤ 1) :
    ∀ a, ‖coeff a (C c' * rescale tL (Lg j - C (constantCoeff (Lg j))))‖ ≤ 1 :=
  norm_coeff_logDerivative_le_one_of_cubicalFrame hR H hSp0 hXp hXt hc' hLg j
    fun P Vu hP ↦ norm_coeff_le_one_of_subst_zero
      (PoincareDefect.constantCoeff_hy hP.2.2.1 _) hζ (hg P Vu hP)

end Tate.LogDerivativeIntegral
