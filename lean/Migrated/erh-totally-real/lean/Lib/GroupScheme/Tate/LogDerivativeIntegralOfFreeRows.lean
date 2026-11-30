import Lib.GroupScheme.Tate.LogDerivativeUnitOfCube
import Mathlib

/-!
# Integrality of the scaled logarithmic derivative of a cubical frame, without the unit input

`Tate.LogDerivativeUnitOfCube.isLeastDegUnit_logDerivative_of_cubicalFrame` proves three things
on the series `Nj = c' · (Lg j − Lg j (0))(tL · Z)`: it is integral, its coefficient at the power
`p ^ dd` of the Lie variable `emb (s₀, 0)` is a unit, and no other coefficient of degree
`≤ p ^ dd` is a unit. This file proves the first clause alone, from the hypotheses which that
clause uses. Neither the tower of points, nor the pairing, nor the side of the first prime
(endomorphisms, generators, eigenbasis, cotangent presentation, kernel point), nor the kernel
point of the conjugate prime, nor the duality of the marks is needed.

The proof follows the chain of the original theorem and keeps, in each link, the part which does
not depend on the unit:

* `norm_coeff_of_defect` (from `Tate.MarkedDefectCoupling.isLeastDegUnit_of_defect`): in marked
  parameters, `H = cj · p · hs(lam · Eg(Z))` is integral as soon as the defect
  `p · hs − hs ∘ [p]` and the adjoint comparison are integral. The scaled defect `Ds` is integral
  (`Tate.MarkedDefectCoupling.norm_coeff_defect_lt_one`), the exponential `Eg` is the integral
  exponential of the scaled family of `[p]` (which exists without any hypothesis on the leading
  coefficients of `[π]`: `Tate.ScaledExponential.exists_integral_logarithm`,
  `Tate.ScaledExponential.exists_integral_exponential`), and `Ds ∘ Eg = H − p⁻¹ · H(pZ)`.
* `norm_coeff_of_chart` (from `Tate.MarkedDefectChart.isLeastDegUnit_of_chart`): the same on a
  diagonalising chart, without a point.
* `norm_coeff_all_variables` (from `Tate.LieVariableBridge.isLeastDegUnit_all_variables`): from
  the marked variables of the factor to all Lie variables.
* `norm_coeff_logDerivative_le_one_of_freeRows`: the main theorem, for a cubical frame.
-/

open MvPowerSeries Matrix

open Tate.FormalInverse Tate.MarkedParameters Tate.DiagonalCommutant Tate.LeadingCoefficient
  Tate.CarryWeightMinimum Tate.ScaledMulPi Tate.ScaledEndomorphisms Tate.OccupiedRows
  Tate.MarkedCharacterValuation Tate.CharacterValuation Tate.ScaledExponential
  Tate.RescaleSubst Tate.MarkedDefectChart Tate.LieVariableBridge Tate.ParamsJacobian
  Tate.PartialEvaluation Tate.LogDerivativeUnitOfCube

namespace Tate.LogDerivativeIntegralOfFreeRows

/-! ### The marked parameters -/

/-- **Integrality from the defect, in marked parameters.** Let `P` and `G` be the coordinate
series of `[π]` and `[p]` in the marked parameters and `Eg` an exponential of the scaled family
of `G`. Let `s₀` be an occupied row whose next `dd ≥ 1` rows are unoccupied, `cj` a scalar with
`‖cj‖ · ‖lam (s₀,0)‖ ^ p ^ dd = 1` and `‖cj · p‖ < 1`, and `hs` a series with zero constant term
(not assumed integral) such that the defect `p · hs − hs ∘ G` is integral and
`hs ∘ ε − ζ ^ p ^ (s₀ + dd) · hs` is integral. Then the series `H = cj · p · hs(lam · Eg(Z))` is
integral. This is the first clause of `Tate.MarkedDefectCoupling.isLeastDegUnit_of_defect`,
without its hypotheses `hlead` (the leading coefficients of `[π]`) and `hunit`. -/
theorem norm_coeff_of_defect {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*} [NormedField K]
    [IsUltrametricDist K] [hp : Fact p.Prime] (hh : 0 < h) (hram : 0 < ram)
    {t : ℕ → K} {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (hc0 : (p : K) ≠ 0) (hc : ‖(p : K)‖ ≤ ‖π0‖)
    {P G : Coord h d → MvPowerSeries (Coord h d) K}
    -- the endomorphism `[π]`
    (hPint : ∀ x a, ‖coeff a (P x)‖ ≤ 1) (hPconst : ∀ x, constantCoeff (P x) = 0)
    (hPchar : ∀ x a, coeff a (P x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 → coeff (Finsupp.single y 1) (P x) =
      if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0)
    (hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (P x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (P x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    -- the endomorphism `[p]`
    (hGint : ∀ x a, ‖coeff a (G x)‖ ≤ 1) (hGconst : ∀ x, constantCoeff (G x) = 0)
    (hGchar : ∀ x a, coeff a (G x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ (x.1 : ℕ))
    (hGlin : ∀ x y, coeff (Finsupp.single y 1) (G x) = if y = x then (p : K) else 0)
    (hcomm : ∀ x, (G x).subst P = (P x).subst G)
    (hpK : ‖(p : K)‖ < 1)
    -- the exponential of the formal group in the scaled coordinates
    {Eg : Coord h d → MvPowerSeries (Coord h d) K} (hEg0 : ∀ x, constantCoeff (Eg x) = 0)
    (hEg1 : ∀ x y, coeff (Finsupp.single y 1) (Eg x) = if y = x then 1 else 0)
    (hEgfe : ∀ x, (scaled t π0 G x).subst Eg = (Eg x).subst (fun y ↦ C (p : K) * X y))
    -- the root of unity and the rows
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    {s₀ : Occ h d} {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → d (((s₀.1 : ℕ) + n) % h) = 0)
    {cj : K} (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1) (hcjp : ‖cj * (p : K)‖ < 1)
    -- the logarithmic derivative in the marked parameters
    {hs : MvPowerSeries (Coord h d) K} (hs0 : constantCoeff hs = 0)
    (hD : ∀ a, ‖coeff a (C (p : K) * hs - hs.subst G)‖ ≤ 1)
    (hg : ∀ a, ‖coeff a (hs.subst (fun x : Coord h d ↦ C (ζ ^ p ^ (x.1 : ℕ)) * X x) -
      C (ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * hs)‖ ≤ 1) (a : Coord h d →₀ ℕ) :
    ‖coeff a (C (cj * (p : K)) * (rescale (lam t π0) hs).subst Eg)‖ ≤ 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hl0 : ∀ x : Coord h d, lam t π0 x ≠ 0 := lam_ne_zero hp2 hπ ht
  have hDs := (Tate.MarkedDefectCoupling.norm_coeff_defect_lt_one hh hram hπ ht hc0 hc hPint
    hPconst hPchar hshift hlast hlast0 hGint hGconst hGchar hGlin hcomm hpK hζ hdd hfree hcj hcjp
    hs0 hD hg).1
  have hHlin := Tate.MarkedDefectCoupling.norm_coeff_single_lt_one hram hπ ht hpK hEg0 hEg1 hζ
    hdd hfree hcjp hg
  have hrel := Tate.MarkedDefectCoupling.subst_scaled_defect hl0 hGconst hc0 hEg0
    (fun x ↦ hEgfe x) hs cj
  have hH0 : constantCoeff (C (cj * (p : K)) * (rescale (lam t π0) hs).subst Eg) = 0 := by
    have hr0 : constantCoeff (rescale (lam t π0) hs) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
        hs0, mul_zero]
    rw [map_mul, constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hEg0) hEg0 hr0,
      mul_zero]
  -- the integral exponential of the scaled family of `[p]`
  have hW := norm_coeff_W_le_one hp2 hh hram hπ ht hc0 hc hPint hPconst hPchar hshift hlast
    hlast0 hGint hGconst hGchar hGlin hcomm
  have hW0 := constantCoeff_W t π0 (p : K) hGconst
  have hW1 := coeff_single_W hp2 hπ ht hc0 hGlin
  obtain ⟨L, hL0, hL1, hfe, hL, hLW⟩ := exists_integral_logarithm hc0 hpK hW hW0 hW1
  obtain ⟨E, hE, hE0, -, -, hEL, -, -⟩ :=
    exists_integral_exponential hc0 hW0 hL0 hL1 hfe hL hLW
  have hGW := scaled_eq_C_mul_W t π0 hc0 G
  have hcn : ∀ n : ℕ, 2 ≤ n → (p : K) ^ n ≠ (p : K) := fun n hn h1 ↦ by
    have h2 := pow_lt_self_of_lt_one₀ (norm_pos_iff.mpr hc0) hpK (n := n) (by omega)
    rw [← norm_pow, h1] at h2
    exact lt_irrefl _ h2
  -- the exponential of the consumer is the integral exponential
  have hEgE : Eg = E :=
    Tate.MarkedUnitCoupling.exponential_unique hcn hW0 hL0 hL1 hfe hEL hEg0 hEg1 fun x ↦ by
      rw [← hGW x]
      exact hEgfe x
  subst hEgE
  rcases Nat.lt_or_ge a.degree 2 with h2 | h2
  · rcases Nat.lt_or_ge a.degree 1 with h1 | h1
    · have ha0 : a = 0 := (Finsupp.degree_eq_zero_iff a).mp (by omega)
      rw [ha0, coeff_zero_eq_constantCoeff_apply, hH0, norm_zero]
      exact zero_le_one
    · obtain ⟨y, rfl⟩ := Tate.ScaledLogarithm.exists_eq_single_of_degree_eq_one
        (le_antisymm (by omega) h1)
      exact (hHlin y).le
  · rw [Tate.UnitCouplingReduction.norm_coeff_eq_of_two_le hpK hrel h2]
    exact Tate.LimitEndomorphism.norm_coeff_subst_le hDs hE hE0 a

/-! ### The diagonalising chart -/

/-- **Integrality on a diagonalising chart.** Let `Φ` be integral coordinates with an integral
inverse `Ψ`, in which the limit endomorphism `Sε` is diagonal with the scalars `ζ ^ p ^ s` on
the coordinates `(s, i)` and `0` on the complement, and `Sπ` maps the coordinate `(s, i)` to
`(s, i + 1)`. Let `t s` be scalars of norm `p ^ (-ρ s)`, `s₀` an occupied row whose next `dd ≥ 1`
rows are unoccupied, `cj` a scalar with `‖cj‖ · ‖lam (s₀,0)‖ ^ p ^ dd = 1` and `‖cj · p‖ < 1`,
and `hy` a series on the chart with zero constant term such that the defect `p · hy − hy ∘ Sp`
and the series `hy ∘ Sε − ζ ^ p ^ (s₀ + dd) · hy` are integral. Let `Eg` be an exponential of
`[p]` in the scaled marked coordinates. Then the series `H = cj · p · hs(lam · Eg(Z))`, where
`hs` is the restriction of `hy ∘ Ψ` to the slice of the marked coordinates, is integral. This is
the first clause of `Tate.MarkedDefectChart.isLeastDegUnit_of_chart`, without its point and
without its hypothesis `hunit`. -/
theorem norm_coeff_of_chart {p h ram : ℕ} {d : ℕ → ℕ} {K : Type*}
    [NormedField K] [IsUltrametricDist K] [hp : Fact p.Prime] (hh : 0 < h)
    (hram : 0 < ram) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    {ι τ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ'] [DecidableEq τ']
    -- the three endomorphisms
    {Sε Sπ Sp : ι → MvPowerSeries ι K} (hSε0 : ∀ i, constantCoeff (Sε i) = 0)
    (hSπ : ∀ i a, ‖coeff a (Sπ i)‖ ≤ 1) (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0)
    (hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1) (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hπε : ∀ i, (Sπ i).subst Sε = (Sε i).subst Sπ)
    (hpε : ∀ i, (Sp i).subst Sε = (Sε i).subst Sp)
    (hpπ : ∀ i, (Sp i).subst Sπ = (Sπ i).subst Sp)
    (hSplin : ∀ i j, coeff (Finsupp.single j 1) (Sp i) = if j = i then (p : K) else 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    -- the coordinates
    {Φ : Coord h d ⊕ τ' → MvPowerSeries ι K} {Ψ : ι → MvPowerSeries (Coord h d ⊕ τ') K}
    (hΦ : ∀ z a, ‖coeff a (Φ z)‖ ≤ 1) (hΦ0 : ∀ z, constantCoeff (Φ z) = 0)
    (hΨ : ∀ j a, ‖coeff a (Ψ j)‖ ≤ 1) (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0)
    (hΦΨ : ∀ z, (Φ z).subst Ψ = X z) (hΨΦ : ∀ j, (Ψ j).subst Φ = X j)
    (hJ : jac Φ * jac Ψ = 1)
    (hE : conj Φ Ψ Sε = diag (Sum.elim (fun x : Coord h d ↦ ζ ^ p ^ (x.1 : ℕ)) fun _ ↦ 0))
    (hshiftΦ : ∀ x y : Coord h d, (y.1 : ℕ) = x.1 → (y.2 : ℕ) = (x.2 : ℕ) + 1 →
      conj Φ Ψ Sπ (Sum.inl x) = X (Sum.inl y))
    (hrow : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖(jac Φ * jac Sπ * jac Ψ) (Sum.inl x) (Sum.inl y)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hrow0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖(jac Φ * jac Sπ * jac Ψ) (Sum.inl x) (Sum.inl y)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    -- the scales
    {t : ℕ → K} (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    -- the target
    {s₀ : Occ h d} {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → d (((s₀.1 : ℕ) + n) % h) = 0)
    {cj : K} (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1) (hcjp : ‖cj * (p : K)‖ < 1)
    -- the logarithmic derivative on the chart
    {hy : MvPowerSeries ι K} (hy0 : constantCoeff hy = 0)
    (hD : ∀ a, ‖coeff a (C (p : K) * hy - hy.subst Sp)‖ ≤ 1)
    (hg : ∀ a, ‖coeff a (hy.subst Sε - C (ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * hy)‖ ≤ 1)
    -- the exponential of the formal group in the scaled marked coordinates
    {Eg : Coord h d → MvPowerSeries (Coord h d) K} (hEg0 : ∀ x, constantCoeff (Eg x) = 0)
    (hEg1 : ∀ x y, coeff (Finsupp.single y 1) (Eg x) = if y = x then 1 else 0)
    (hEgfe : ∀ x, (scaled t π0 (restr (conj Φ Ψ Sp)) x).subst Eg =
      (Eg x).subst (fun y ↦ C (p : K) * X y)) (a : Coord h d →₀ ℕ) :
    ‖coeff a (C (cj * (p : K)) * (rescale (lam t π0)
      ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K)).subst Eg)‖ ≤ 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hq2 : 2 ≤ p ^ h := hp2.trans (Nat.le_self_pow hh.ne' p)
  have hn0 : 0 < p ^ h - 1 := by omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn0.ne'
  have hmod : ∀ u v : ℕ, ζ ^ u = ζ ^ v → u ≡ v [MOD p ^ h - 1] := modEq_of_pow_eq_pow hn0 hζ
  have hss := hasSubst_of_constantCoeff_zero
    (constantCoeff_slice (R := K) (σ := Coord h d) (τ' := τ'))
  have hΨs := hasSubst_of_constantCoeff_zero hΨ0
  -- the scalars
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hpK1 : ‖(p : K)‖ < 1 := by
    rw [hpK]
    exact inv_lt_one_of_one_lt₀ hp1
  have hc0 : (p : K) ≠ 0 := norm_ne_zero_iff.mp (by rw [hpK]; exact (inv_pos.mpr hp0).ne')
  have hc : ‖(p : K)‖ ≤ ‖π0‖ := by
    have hr : (1 : ℝ) ≤ (ram : ℝ) := by exact_mod_cast hram
    rw [hpK, hπ, ← Real.rpow_neg_one]
    refine Real.rpow_le_rpow_of_exponent_le hp1.le (neg_le_neg ?_)
    rw [div_le_one (by linarith)]
    exact hr
  -- the two endomorphisms in the new coordinates
  have hQπ0 := constantCoeff_conj (Φ := Φ) (Ψ := Ψ) (S := Sπ) hΦ0 hΨ0 hSπ0
  have hQp0 := constantCoeff_conj (Φ := Φ) (Ψ := Ψ) (S := Sp) hΦ0 hΨ0 hSp0
  have hQπ1 : ∀ i a, ‖coeff a (conj Φ Ψ Sπ i)‖ ≤ 1 := norm_coeff_conj_le hΦ hΨ hΨ0 hSπ hSπ0
  have hQp1 : ∀ i a, ‖coeff a (conj Φ Ψ Sp i)‖ ≤ 1 := norm_coeff_conj_le hΦ hΨ hΨ0 hSp hSp0
  have hQπc : ∀ i, (conj Φ Ψ Sπ i).subst (conj Φ Ψ Sε) =
      (conj Φ Ψ Sε i).subst (conj Φ Ψ Sπ) := conj_comm hΦ0 hΨ0 hΨΦ hSπ0 hSε0 hπε
  have hQpc : ∀ i, (conj Φ Ψ Sp i).subst (conj Φ Ψ Sε) =
      (conj Φ Ψ Sε i).subst (conj Φ Ψ Sp) := conj_comm hΦ0 hΨ0 hΨΦ hSp0 hSε0 hpε
  rw [hE] at hQπc hQpc
  have hQπs : ∀ y, (conj Φ Ψ Sπ (Sum.inr y)).subst slice = (0 : MvPowerSeries (Coord h d) K) :=
    subst_slice_inr_eq_zero hζ0 hQπ0 hQπc
  have hQps : ∀ y, (conj Φ Ψ Sp (Sum.inr y)).subst slice = (0 : MvPowerSeries (Coord h d) K) :=
    subst_slice_inr_eq_zero hζ0 hQp0 hQpc
  have hQεs : ∀ y, (conj Φ Ψ Sε (Sum.inr y)).subst slice = (0 : MvPowerSeries (Coord h d) K) :=
    fun y ↦ by
      rw [hE]
      exact subst_slice_diag_inr _ y
  have hQε : restr (conj Φ Ψ Sε) = fun x : Coord h d ↦ C (ζ ^ p ^ (x.1 : ℕ)) * X x := by
    funext x
    rw [hE]
    exact restr_diag (fun x : Coord h d ↦ ζ ^ p ^ (x.1 : ℕ)) x
  -- the hypotheses on `[π]`
  have hPint : ∀ x a, ‖coeff a (restr (conj Φ Ψ Sπ) x)‖ ≤ 1 := fun x a ↦ by
    rw [coeff_restr]
    exact hQπ1 _ _
  have hPconst : ∀ x, constantCoeff (restr (conj Φ Ψ Sπ) x) = 0 := constantCoeff_restr hQπ0
  have hPchar : ∀ x a, coeff a (restr (conj Φ Ψ Sπ) x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ) := fun x a hc ↦
    dvd_of_modEq (by omega) a x (modEq_of_coeff_restr_ne_zero hmod hζ0 hQπ0 hQπc hc)
  have hshift : ∀ x y : Coord h d, (x.2 : ℕ) + 1 < d x.1 →
      coeff (Finsupp.single y 1) (restr (conj Φ Ψ Sπ) x) =
        if ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) then 1 else 0 := by
    intro x y hx
    have hPx : restr (conj Φ Ψ Sπ) x = X (⟨x.1, ⟨(x.2 : ℕ) + 1, hx⟩⟩ : Coord h d) := by
      show (conj Φ Ψ Sπ (Sum.inl x)).subst slice = _
      rw [hshiftΦ x ⟨x.1, ⟨(x.2 : ℕ) + 1, hx⟩⟩ rfl rfl, subst_X hss]
      rfl
    have hiff : y = (⟨x.1, ⟨(x.2 : ℕ) + 1, hx⟩⟩ : Coord h d) ↔
        ((y.1 : ℕ) = x.1 ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · obtain ⟨t, k⟩ := y
        rintro ⟨h1, h2⟩
        obtain rfl : t = x.1 := Fin.ext h1
        exact congrArg (Sigma.mk x.1) (Fin.ext h2)
    rw [hPx, coeff_index_single_X]
    simp only [hiff]
  have hjacπ : ∀ x y, coeff (Finsupp.single y 1) (restr (conj Φ Ψ Sπ) x) =
      (jac Φ * jac Sπ * jac Ψ) (Sum.inl x) (Sum.inl y) := fun x y ↦ by
    rw [coeff_single_restr, ← jac_conj hΦ0 hΨ0 hSπ0]
    rfl
  have hlast : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖coeff (Finsupp.single y 1) (restr (conj Φ Ψ Sπ) x)‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)) :=
    fun x y hx hy ↦ by
      rw [hjacπ]
      exact hrow x y hx hy
  have hlast0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖coeff (Finsupp.single y 1) (restr (conj Φ Ψ Sπ) x)‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)) :=
    fun x y hx hy hy0 ↦ by
      rw [hjacπ]
      exact hrow0 x y hx hy hy0
  -- the hypotheses on `[p]`
  have hGint : ∀ x a, ‖coeff a (restr (conj Φ Ψ Sp) x)‖ ≤ 1 := fun x a ↦ by
    rw [coeff_restr]
    exact hQp1 _ _
  have hGconst : ∀ x, constantCoeff (restr (conj Φ Ψ Sp) x) = 0 := constantCoeff_restr hQp0
  have hGchar : ∀ x a, coeff a (restr (conj Φ Ψ Sp) x) ≠ 0 → ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ Finset.range h, (rowSum d (toFamily d a) s : ℤ) * (p : ℤ) ^ s) -
        (p : ℤ) ^ (x.1 : ℕ) := fun x a hc ↦
    dvd_of_modEq (by omega) a x (modEq_of_coeff_restr_ne_zero hmod hζ0 hQp0 hQpc hc)
  have hjSp : jac Sp = (p : K) • (1 : Matrix ι ι K) := by
    ext i j
    rw [jac_apply, hSplin, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    simp only [eq_comm]
  have hGlin : ∀ x y, coeff (Finsupp.single y 1) (restr (conj Φ Ψ Sp) x) =
      if y = x then (p : K) else 0 := fun x y ↦ by
    have h1 : coeff (Finsupp.single y 1) (restr (conj Φ Ψ Sp) x) =
        (jac Φ * jac Sp * jac Ψ) (Sum.inl x) (Sum.inl y) := by
      rw [coeff_single_restr, ← jac_conj hΦ0 hΨ0 hSp0]
      rfl
    rw [h1, hjSp, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hJ, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp only [Sum.inl.injEq, eq_comm]
  have hcomm : ∀ x, (restr (conj Φ Ψ Sp) x).subst (restr (conj Φ Ψ Sπ)) =
      (restr (conj Φ Ψ Sπ) x).subst (restr (conj Φ Ψ Sp)) :=
    restr_comm hQp0 hQps hQπ0 hQπs (conj_comm hΦ0 hΨ0 hΨΦ hSp0 hSπ0 hpπ)
  -- the transport of the logarithmic derivative
  have hs0 : constantCoeff ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K) = 0 := by
    rw [constantCoeff_subst_of_constantCoeff_eq_zero constantCoeff_slice,
      constantCoeff_subst_of_constantCoeff_eq_zero hΨ0, hy0]
  have hDΨ : ∀ a, ‖coeff a ((C (p : K) * hy - hy.subst Sp).subst Ψ)‖ ≤ 1 :=
    norm_coeff_subst_le' hD hΨ hΨ0
  have hDeq : (((C (p : K) * hy - hy.subst Sp).subst Ψ).subst slice :
      MvPowerSeries (Coord h d) K) =
      C (p : K) * ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K) -
        ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K).subst
          (restr (conj Φ Ψ Sp)) := by
    rw [subst_C_mul_sub hΨs, subst_C_mul_sub hss,
      subst_restr_conj hΦ0 hΨ0 hΦΨ hΨΦ hSp0 hQps hy]
  have hD' : ∀ a, ‖coeff a
      (C (p : K) * ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K) -
        ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K).subst
          (restr (conj Φ Ψ Sp)))‖ ≤ 1 := fun a ↦ by
    rw [← hDeq, coeff_subst_slice]
    exact hDΨ _
  have hgeq : (((hy.subst Sε - C (ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * hy).subst Ψ).subst slice :
      MvPowerSeries (Coord h d) K) =
      ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K).subst
          (fun x : Coord h d ↦ C (ζ ^ p ^ (x.1 : ℕ)) * X x) -
        C (ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)) *
          ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K) := by
    rw [subst_sub_C_mul hΨs, subst_sub_C_mul hss,
      subst_restr_conj hΦ0 hΨ0 hΦΨ hΨΦ hSε0 hQεs hy, hQε]
  have hg' : ∀ a, ‖coeff a
      (((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K).subst
          (fun x : Coord h d ↦ C (ζ ^ p ^ (x.1 : ℕ)) * X x) -
        C (ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)) *
          ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h d) K))‖ ≤ 1 := fun a ↦ by
    rw [← hgeq, coeff_subst_slice]
    exact norm_coeff_subst_le' hg hΨ hΨ0 _
  exact norm_coeff_of_defect hh hram hπ ht hc0 hc hPint hPconst hPchar hshift hlast hlast0 hGint
    hGconst hGchar hGlin hcomm hpK1 hEg0 hEg1 hEgfe hζ hdd hfree hcj hcjp hs0 hD' hg' a

/-! ### All Lie variables -/

/-- **Integrality, from the marked Lie variables of one factor to all Lie variables.** In the
situation of `Tate.LieVariableBridge.isLeastDegUnit_all_variables`, if the series
`cj · p · hs(lam · Eg(Z))` in the scaled marked variables is integral for every exponential `Eg`
of `[p]` there, then the series `N = c' · hy(Xe(tL · ))` in all Lie variables is integral. This
is the first clause of that theorem, from the first clause of its hypothesis `hconcl`. -/
theorem norm_coeff_all_variables {p h : ℕ} {dbar : ℕ → ℕ} {K : Type*}
    [NormedField K] [IsUltrametricDist K]
    {ι τ' : Type*} [Finite ι] [DecidableEq ι] [Finite τ']
    {t : ℕ → K} {π0 : K} (hlam : ∀ x : Coord h dbar, lam t π0 x ≠ 0)
    -- the chart
    {Sp Sεy : ι → MvPowerSeries ι K} (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hSεy0 : ∀ i, constantCoeff (Sεy i) = 0)
    {Φ : Coord h dbar ⊕ τ' → MvPowerSeries ι K} {Ψ : ι → MvPowerSeries (Coord h dbar ⊕ τ') K}
    (hΦ0 : ∀ z, constantCoeff (Φ z) = 0) (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0)
    (hΨΦ : ∀ j, (Ψ j).subst Φ = X j)
    {ζy : K} (hζn : ‖ζy‖ = 1)
    (hE : conj Φ Ψ Sεy =
      diag (Sum.elim (fun x : Coord h dbar ↦ ζy ^ p ^ (x.1 : ℕ)) fun _ ↦ 0))
    -- the exponential of the chart
    {Xe : ι → MvPowerSeries ι K} (hXe0 : ∀ i, constantCoeff (Xe i) = 0)
    (hXp : ∀ i, (Sp i).subst Xe = rescale (fun _ : ι ↦ (p : K)) (Xe i))
    {emb : Coord h dbar → ι} (hemb : Function.Injective emb) {ev : ι → K}
    (hev1 : ∀ x, ev (emb x) = ζy ^ p ^ (x.1 : ℕ))
    (hev0 : ∀ i, i ∉ Set.range emb → ev i = 0)
    (hXε : ∀ i, (Sεy i).subst Xe = rescale ev (Xe i))
    -- the linear parts of the marked coordinates
    {m : Coord h dbar → K} (hm : ∀ x, ‖m x‖ = 1)
    (hlinM : ∀ x i, coeff (Finsupp.single i 1) ((Φ (Sum.inl x)).subst Xe) =
      if i = emb x then m x else 0)
    -- the scales of the consumer
    {tL : ι → K} (htlam : ∀ x, ‖tL (emb x)‖ = ‖lam t π0 x‖)
    (hXt : ∀ i a, ‖coeff a (rescale tL (Xe i))‖ ≤ 1)
    -- the logarithmic derivative
    {hy : MvPowerSeries ι K} {s₀ : Occ h dbar} {dd : ℕ}
    (hg : ∀ a, ‖coeff a (hy.subst Sεy - C (ζy ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * hy)‖ ≤ 1)
    {cj c' : K} (hc' : ‖c'‖ = ‖cj * (p : K)‖) (hcjp : ‖cj * (p : K)‖ < 1)
    -- the statement in the marked variables
    (hconcl : ∀ Eg : Coord h dbar → MvPowerSeries (Coord h dbar) K,
      (∀ x, constantCoeff (Eg x) = 0) →
      (∀ x x', coeff (Finsupp.single x' 1) (Eg x) = if x' = x then 1 else 0) →
      (∀ x, (scaled t π0 (restr (conj Φ Ψ Sp)) x).subst Eg =
        (Eg x).subst (fun x' ↦ C (p : K) * X x')) →
      ∀ a, ‖coeff a (C (cj * (p : K)) * (rescale (lam t π0)
        ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h dbar) K)).subst Eg)‖ ≤ 1)
    (β : ι →₀ ℕ) : ‖coeff β (C c' * rescale tL (hy.subst Xe))‖ ≤ 1 := by
  have hζ0 : ζy ≠ 0 := norm_ne_zero_iff.mp (by rw [hζn]; exact one_ne_zero)
  have hm0 : ∀ x, m x ≠ 0 := fun x ↦ norm_ne_zero_iff.mp (by rw [hm x]; exact one_ne_zero)
  have hXes := hasSubst_of_constantCoeff_zero hXe0
  have hΦs := hasSubst_of_constantCoeff_zero hΦ0
  have hΨs := hasSubst_of_constantCoeff_zero hΨ0
  have hSps := hasSubst_of_constantCoeff_zero hSp0
  have hSεs := hasSubst_of_constantCoeff_zero hSεy0
  have hρ0 := constantCoeff_res (R := K) emb
  have hρs := hasSubst_of_constantCoeff_zero hρ0
  have hss := hasSubst_of_constantCoeff_zero
    (constantCoeff_slice (R := K) (σ := Coord h dbar) (τ' := τ'))
  obtain ⟨ζc, hζc⟩ : ∃ ζc : K, ζc = ζy ^ p ^ (((s₀.1 : ℕ) + dd) % h) := ⟨_, rfl⟩
  rw [← hζc] at hg
  have hζcn : ‖ζc‖ = 1 := by rw [hζc, norm_pow, hζn, one_pow]
  obtain ⟨F, hF⟩ : ∃ F : MvPowerSeries ι K, F = hy.subst Xe := ⟨_, rfl⟩
  rw [← hF]
  -- Step 1: monomials outside the factor
  have hcoefN : ∀ β : ι →₀ ℕ, coeff β (C c' * rescale tL F) =
      c' * ((β.prod fun i n ↦ tL i ^ n) * coeff β F) := fun β ↦ by
    rw [coeff_C_mul, coeff_rescale]
  have hadj : rescale ev F - C ζc * F = (hy.subst Sεy - C ζc * hy).subst Xe := by
    rw [subst_sub_C_mul hXes, subst_subst_eq_rescale hSεs hXes hXε, hF]
  have hgint : ∀ β, ‖coeff β (rescale tL ((hy.subst Sεy - C ζc * hy).subst Xe))‖ ≤ 1 := by
    intro β
    rw [rescale_subst tL hXes]
    exact norm_coeff_subst_le' hg hXt (fun i ↦ constantCoeff_rescale_eq_zero tL (hXe0 i)) β
  have hout : ∀ (β : ι →₀ ℕ) (i : ι), i ∉ Set.range emb → β i ≠ 0 →
      ‖coeff β (C c' * rescale tL F)‖ < 1 := by
    intro β i hi hβi
    have hprod : (β.prod fun j n ↦ ev j ^ n) = 0 := by
      refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hβi) ?_
      show ev i ^ β i = 0
      rw [hev0 i hi, zero_pow hβi]
    have h1 : coeff β ((hy.subst Sεy - C ζc * hy).subst Xe) = -(ζc * coeff β F) := by
      rw [← hadj, map_sub, coeff_rescale, coeff_C_mul, hprod, zero_mul, zero_sub]
    have h2 := hgint β
    rw [coeff_rescale, h1, norm_mul, norm_neg, norm_mul, hζcn, one_mul, ← norm_mul] at h2
    rw [hcoefN, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) h2) (hc'.trans_lt hcjp)
  -- Step 2: the restricted exponential
  obtain ⟨Mf, hMf⟩ : ∃ Mf : Coord h dbar ⊕ τ' → MvPowerSeries ι K,
      Mf = fun z ↦ (Φ z).subst Xe := ⟨_, rfl⟩
  have hMf0 : ∀ z, constantCoeff (Mf z) = 0 := fun z ↦ by
    rw [hMf]
    exact constantCoeff_subst_eq_zero hXes hXe0 (hΦ0 z)
  have hMfs := hasSubst_of_constantCoeff_zero hMf0
  have hΨMf : ∀ j, (Ψ j).subst Mf = Xe j := fun j ↦ by
    rw [hMf, ← subst_comp_subst_apply hΦs hXes, hΨΦ j, subst_X hXes]
  have hΨMf' : ∀ f : MvPowerSeries ι K, (f.subst Ψ).subst Mf = f.subst Xe := fun f ↦ by
    rw [subst_comp_subst_apply hΨs hMfs]
    exact congrArg (fun a ↦ subst a f) (funext hΨMf)
  have hconjp : ∀ z, (conj Φ Ψ Sp z).subst Mf = rescale (fun _ : ι ↦ (p : K)) (Mf z) :=
    fun z ↦ by
      show (((Φ z).subst Sp).subst Ψ).subst Mf = _
      rw [hΨMf', subst_subst_eq_rescale hSps hXes hXp, hMf]
  have hconjε : ∀ z, (conj Φ Ψ Sεy z).subst Mf = rescale ev (Mf z) := fun z ↦ by
    show (((Φ z).subst Sεy).subst Ψ).subst Mf = _
    rw [hΨMf', subst_subst_eq_rescale hSεs hXes hXε, hMf]
  have hinr : ∀ w : τ', (Mf (Sum.inr w)).subst (res emb) = (0 : MvPowerSeries (Coord h dbar) K) :=
    by
      intro w
      have h0 : rescale ev (Mf (Sum.inr w)) = 0 := by
        rw [← hconjε, hE]
        show (C (0 : K) * X (Sum.inr w) : MvPowerSeries (Coord h dbar ⊕ τ') K).subst Mf = _
        rw [map_zero, zero_mul, ← coe_substAlgHom hMfs, map_zero]
      ext b
      have h1 := congrArg (coeff (b.mapDomain emb)) h0
      rw [coeff_rescale, map_zero, Finsupp.prod_mapDomain_index_inj hemb] at h1
      rw [coeff_subst_res hemb, map_zero]
      refine (mul_eq_zero.mp h1).resolve_left ?_
      rw [Finsupp.prod]
      refine Finset.prod_ne_zero_iff.mpr fun x _ ↦ pow_ne_zero _ ?_
      rw [hev1]
      exact pow_ne_zero _ hζ0
  obtain ⟨M, hM⟩ : ∃ M : Coord h dbar → MvPowerSeries (Coord h dbar) K,
      M = fun x ↦ (Mf (Sum.inl x)).subst (res emb) := ⟨_, rfl⟩
  have hM0 : ∀ x, constantCoeff (M x) = 0 := fun x ↦ by
    rw [hM]
    exact constantCoeff_subst_eq_zero hρs hρ0 (hMf0 _)
  have hMs := hasSubst_of_constantCoeff_zero hM0
  have hslice : ∀ f' : MvPowerSeries (Coord h dbar ⊕ τ') K,
      (f'.subst Mf).subst (res emb) = (f'.subst slice : MvPowerSeries (Coord h dbar) K).subst M :=
    by
      intro f'
      rw [subst_comp_subst_apply hMfs hρs, subst_comp_subst_apply hss hMs]
      congr 1
      funext z
      cases z with
      | inl x =>
        refine Eq.trans ?_ (subst_X hMs x).symm
        rw [hM]
      | inr w =>
        change _ = subst M (0 : MvPowerSeries (Coord h dbar) K)
        rw [hinr w, ← coe_substAlgHom hMs, map_zero]
  have hG : ∀ x, (restr (conj Φ Ψ Sp) x).subst M = rescale (fun _ ↦ (p : K)) (M x) :=
    fun x ↦ by
      show ((conj Φ Ψ Sp (Sum.inl x)).subst slice : MvPowerSeries (Coord h dbar) K).subst M = _
      rw [← hslice, hconjp, subst_res_rescale hemb, hM]
  have hMlin : ∀ x x', coeff (Finsupp.single x' 1) (M x) = if x' = x then m x else 0 :=
    fun x x' ↦ by
      rw [hM, coeff_subst_res hemb, Finsupp.mapDomain_single, hMf, hlinM]
      simp only [hemb.eq_iff]
  -- Step 3: the exponential of `[p]` in the scaled marked variables
  obtain ⟨δ, hδ⟩ : ∃ δ : Coord h dbar → K, δ = fun x ↦ lam t π0 x / m x := ⟨_, rfl⟩
  have hδn : ∀ x, ‖tL (emb x)‖ = ‖δ x‖ := fun x ↦ by
    rw [hδ, norm_div, hm x, div_one, htlam x]
  obtain ⟨Eg, hEg⟩ : ∃ Eg : Coord h dbar → MvPowerSeries (Coord h dbar) K,
      Eg = fun x ↦ C (lam t π0 x)⁻¹ * rescale δ (M x) := ⟨_, rfl⟩
  have hEg0 : ∀ x, constantCoeff (Eg x) = 0 := fun x ↦ by
    rw [hEg, map_mul, constantCoeff_rescale_eq_zero δ (hM0 x), mul_zero]
  have hEgs := hasSubst_of_constantCoeff_zero hEg0
  have hEg1 : ∀ x x', coeff (Finsupp.single x' 1) (Eg x) = if x' = x then 1 else 0 :=
    fun x x' ↦ by
      rw [hEg, coeff_C_mul, coeff_rescale,
        Finsupp.prod_single_index (h := fun y n ↦ δ y ^ n) (pow_zero _), pow_one, hMlin]
      split_ifs with hx
      · rw [hx, hδ, div_mul_cancel₀ _ (hm0 x), inv_mul_cancel₀ (hlam x)]
      · rw [mul_zero, mul_zero]
  have hlamEg : (fun x ↦ lam t π0 x • Eg x) = fun x ↦ rescale δ (M x) := funext fun x ↦ by
    rw [hEg, smul_eq_C_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hlam x), map_one, one_mul]
  have hsubstEg : ∀ f : MvPowerSeries (Coord h dbar) K,
      (rescale (lam t π0) f).subst Eg = rescale δ (f.subst M) := fun f ↦ by
    rw [subst_rescale _ hEgs, rescale_subst δ hMs]
    exact congrArg (fun a ↦ subst a f) hlamEg
  have hEgfe : ∀ x, (scaled t π0 (restr (conj Φ Ψ Sp)) x).subst Eg =
      (Eg x).subst (fun x' ↦ C (p : K) * X x') := fun x ↦ by
    show (C (lam t π0 x)⁻¹ * rescale (lam t π0) (restr (conj Φ Ψ Sp) x)).subst Eg = _
    rw [Tate.MarkedDefectCoupling.subst_C_mul hEgs, hsubstEg, hG x,
      Tate.DefectWeight.subst_C_mul_X_fam, hEg]
    ext a
    simp only [coeff_C_mul, coeff_rescale]
    ring
  -- Step 4: comparison of the coefficients on the factor
  have hH : C (cj * (p : K)) * (rescale (lam t π0)
      ((hy.subst Ψ).subst slice : MvPowerSeries (Coord h dbar) K)).subst Eg =
      C (cj * (p : K)) * rescale δ (F.subst (res emb)) := by
    rw [hsubstEg, ← hslice, hΨMf', hF]
  have h1 := hconcl Eg hEg0 hEg1 hEgfe
  rw [hH] at h1
  have hnorm : ∀ b : Coord h dbar →₀ ℕ, ‖coeff (b.mapDomain emb) (C c' * rescale tL F)‖ =
      ‖coeff b (C (cj * (p : K)) * rescale δ (F.subst (res emb)))‖ := fun b ↦ by
    rw [hcoefN, coeff_C_mul, coeff_rescale, coeff_subst_res hemb,
      Finsupp.prod_mapDomain_index_inj hemb, norm_mul c', norm_mul (cj * (p : K)), hc',
      norm_mul (b.prod fun x n ↦ tL (emb x) ^ n), norm_mul (b.prod fun x n ↦ δ x ^ n),
      norm_prod_pow_congr hδn b]
  -- Step 5: conclusion
  rcases exists_eq_mapDomain_or_exists_notMem_range hemb β with ⟨b, rfl⟩ | ⟨i, hi, hβi⟩
  · rw [hnorm]
    exact h1 b
  · exact (hout β i hi hβi).le

/-! ### The main theorem -/

/-- **Integrality of the scaled logarithmic derivative of a cubical frame, for free rows.** Let
`(θ, Xe)` be a cubical frame over the unit ball `R` of `K`, with the series `Sp` of
multiplication by `p`, the chart of the conjugate prime (endomorphisms `Sεy`, `Sπy`, coordinates
`Φ`, `Ψ`, scales `t`), an occupied row `s₀` whose next `dd ≥ 1` rows are unoccupied, the scalar
`cj`, the exponential facts on `Xe` and the logarithmic derivatives `Lg` of `θ`. Let `j` be a
Lie variable such that the column `j` of the Jacobian of `Xe` is integral (`hVk`) and such that,
for every Poincaré series `P` of the frame (`IsPoincare`), the adjoint comparison holds for the
function `hy P v` of this column `v` (`hg`). Then the series
`Nj = c' · (Lg j − Lg j (0))(tL · Z)` is integral.

This is the first clause of
`Tate.LogDerivativeUnitOfCube.isLeastDegUnit_logDerivative_of_cubicalFrame`, without the tower,
the pairing, the side of the first prime, the kernel point of the conjugate prime and the
duality of the marks. The column `fun z ↦ V z k` of the eigenbasis of that theorem is here the
column `fun i ↦ jac Xe i j` (they are equal by its hypothesis `hcol`). -/
theorem norm_coeff_logDerivative_le_one_of_freeRows {p h ram : ℕ} {dbar : ℕ → ℕ} {K : Type*}
    [NormedField K] [IsUltrametricDist K] [CharZero K] [hp : Fact p.Prime]
    (hh : 0 < h) (hram : 0 < ram) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    {ι τ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ'] [DecidableEq τ']
    -- the cubical frame over the unit ball
    {R : Subring K} (hR : ∀ a : K, a ∈ R ↔ ‖a‖ ≤ 1)
    {θ : MvPowerSeries ι K} {Xe : ι → MvPowerSeries ι K} (H : Cubical.CubicalFrame R θ Xe)
    -- the multiplication by `p`
    {Sp : ι → MvPowerSeries ι K}
    (hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1) (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hSplin : ∀ i j, coeff (Finsupp.single j 1) (Sp i) = if j = i then (p : K) else 0)
    -- (Y) the endomorphisms of the conjugate prime
    {Sεy Sπy : ι → MvPowerSeries ι K} (hSεy0 : ∀ i, constantCoeff (Sεy i) = 0)
    (hSπy : ∀ i a, ‖coeff a (Sπy i)‖ ≤ 1) (hSπy0 : ∀ i, constantCoeff (Sπy i) = 0)
    (hπεy : ∀ i, (Sπy i).subst Sεy = (Sεy i).subst Sπy)
    (hpεy : ∀ i, (Sp i).subst Sεy = (Sεy i).subst Sp)
    (hpπy : ∀ i, (Sp i).subst Sπy = (Sπy i).subst Sp)
    {ζy : K} (hζy : IsPrimitiveRoot ζy (p ^ h - 1))
    -- (Y) the coordinates
    {Φ : Coord h dbar ⊕ τ' → MvPowerSeries ι K}
    {Ψ : ι → MvPowerSeries (Coord h dbar ⊕ τ') K}
    (hΦ : ∀ z a, ‖coeff a (Φ z)‖ ≤ 1) (hΦ0 : ∀ z, constantCoeff (Φ z) = 0)
    (hΨ : ∀ j a, ‖coeff a (Ψ j)‖ ≤ 1) (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0)
    (hΦΨ : ∀ z, (Φ z).subst Ψ = X z) (hΨΦ : ∀ j, (Ψ j).subst Φ = X j)
    (hJ : jac Φ * jac Ψ = 1)
    (hE : conj Φ Ψ Sεy =
      diag (Sum.elim (fun x : Coord h dbar ↦ ζy ^ p ^ (x.1 : ℕ)) fun _ ↦ 0))
    (hshiftΦ : ∀ x x' : Coord h dbar, (x'.1 : ℕ) = x.1 → (x'.2 : ℕ) = (x.2 : ℕ) + 1 →
      conj Φ Ψ Sπy (Sum.inl x) = X (Sum.inl x'))
    (hjrow : ∀ x x' : Coord h dbar, (x.2 : ℕ) + 1 = dbar x.1 → (x'.1 : ℕ) = x.1 →
      ‖(jac Φ * jac Sπy * jac Ψ) (Sum.inl x) (Sum.inl x')‖ ≤ ‖π0‖ ^ (dbar x.1 - (x'.2 : ℕ)))
    (hjrow0 : ∀ x x' : Coord h dbar, (x.2 : ℕ) + 1 = dbar x.1 → (x'.1 : ℕ) = x.1 →
      (x'.2 : ℕ) = 0 →
      ‖(jac Φ * jac Sπy * jac Ψ) (Sum.inl x) (Sum.inl x')‖ = ‖π0‖ ^ (dbar x.1 - (x'.2 : ℕ)))
    -- (Y) the scales
    {t : ℕ → K} (ht : ∀ s < h, 0 < dbar s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar ram) s : ℚ) : ℝ)))
    -- (Y) the target
    {s₀ : Occ h dbar} {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → dbar (((s₀.1 : ℕ) + n) % h) = 0)
    {cj : K} (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1) (hcjp : ‖cj * (p : K)‖ < 1)
    -- the direction: the column `j` of the Jacobian of `Xe` is integral
    (j : ι) (hVk : ∀ z, ‖jac Xe z j‖ ≤ 1)
    -- (Y) the adjoint comparison, for every Poincaré series
    (hg : ∀ P Vu : MvPowerSeries (ι ⊕ ι) K, IsPoincare p θ Xe Sp P Vu →
      ∀ a, ‖coeff a ((PoincareDefect.hy P fun z ↦ jac Xe z j).subst Sεy -
        C (ζy ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * PoincareDefect.hy P fun z ↦ jac Xe z j)‖ ≤ 1)
    -- the exponential of the chart
    (hXp : ∀ i, (Sp i).subst Xe = rescale (fun _ : ι ↦ (p : K)) (Xe i))
    {emb : Coord h dbar → ι} (hemb : Function.Injective emb) {ev : ι → K}
    (hev1 : ∀ x, ev (emb x) = ζy ^ p ^ (x.1 : ℕ))
    (hev0 : ∀ i, i ∉ Set.range emb → ev i = 0)
    (hXε : ∀ i, (Sεy i).subst Xe = rescale ev (Xe i))
    -- the linear parts of the marked coordinates
    {m : Coord h dbar → K} (hm : ∀ x, ‖m x‖ = 1)
    (hlinM : ∀ x i, coeff (Finsupp.single i 1) ((Φ (Sum.inl x)).subst Xe) =
      if i = emb x then m x else 0)
    -- the scales of the Lie variables
    {tL : ι → K} (htlam : ∀ x, ‖tL (emb x)‖ = ‖lam t π0 x‖)
    (hXt : ∀ i a, ‖coeff a (rescale tL (Xe i))‖ ≤ 1)
    {c' : K} (hc' : ‖c'‖ = ‖cj * (p : K)‖)
    -- the logarithmic derivatives of the frame
    {Lg : ι → MvPowerSeries ι K} (hLg : ∀ j, Lg j * θ = pderiv j θ) :
    ∀ a, ‖coeff a (C c' * rescale tL (Lg j - C (constantCoeff (Lg j))))‖ ≤ 1 := by
  have hSpX : ∀ τ, (Xe τ).subst (fun τ' ↦ (p : K) • (X τ' : MvPowerSeries ι K)) =
      (Sp τ).subst Xe := fun τ ↦ by
    rw [hXp τ, rescale_eq_subst]
    rfl
  obtain ⟨P, Vu, h1, h2, h3, h4, h5⟩ := H.exists_poincareSeries p Sp hSp0 hSpX
  have hVu : ∀ e, ‖coeff e Vu‖ ≤ 1 := fun e ↦ (hR _).1 (h5 e)
  have hPoin : IsPoincare p θ Xe Sp P Vu := ⟨h1, h2, h3, h4, hVu⟩
  have hPsym : swap P = P := by rw [swap_eq_rename, h2]
  have hU : constantCoeff θ ≠ 0 := by
    rw [H.theta_one]
    exact one_ne_zero
  have hK : P.subst (Sum.elim (fun x ↦ rename Sum.inl (Xe x)) fun y ↦ rename Sum.inr (Xe y)) *
      (rename Sum.inl θ * rename Sum.inr θ) =
      C (constantCoeff θ) * θ.subst fun τ ↦ (X (Sum.inl τ) + X (Sum.inr τ)) := by
    rw [H.theta_one, map_one, one_mul]
    exact h1
  have hζn : ‖ζy‖ = 1 := DefectWeight.norm_eq_one_of_isPrimitiveRoot hζy
    (Nat.sub_pos_of_lt (Nat.one_lt_pow hh.ne' hp.out.one_lt)).ne'
  have hyP0 : constantCoeff (PoincareDefect.hy P fun z ↦ jac Xe z j) = 0 :=
    PoincareDefect.constantCoeff_hy h3 _
  have hD : ∀ a, ‖coeff a (C (p : K) * (PoincareDefect.hy P fun z ↦ jac Xe z j) -
      (PoincareDefect.hy P fun z ↦ jac Xe z j).subst Sp)‖ ≤ 1 :=
    PoincareDefect.norm_coeff_defect_le hPsym h3 hSp0 h4 hVu hVk
  intro a
  rw [LogDerivativeLink.scaled_logDerivative_eq hU hK hLg H.x_zero rfl tL c' j]
  exact norm_coeff_all_variables (lam_ne_zero hp.out.two_le hπ ht) hSp0 hSεy0 hΦ0 hΨ0 hΨΦ hζn hE
    H.x_zero hXp hemb hev1 hev0 hXε hm hlinM htlam hXt (hg P Vu hPoin) hc' hcjp
    (fun Eg hEg0 hEg1 hEgfe b ↦ norm_coeff_of_chart hh hram hpK hπ hSεy0 hSπy hSπy0 hSp hSp0
      hπεy hpεy hpπy hSplin hζy hΦ hΦ0 hΨ hΨ0 hΦΨ hΨΦ hJ hE hshiftΦ hjrow hjrow0 ht hdd hfree
      hcj hcjp hyP0 hD (hg P Vu hPoin) hEg0 hEg1 hEgfe b) a

end Tate.LogDerivativeIntegralOfFreeRows
