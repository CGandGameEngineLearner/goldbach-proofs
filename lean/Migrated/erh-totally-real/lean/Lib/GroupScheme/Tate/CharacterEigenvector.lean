import Lib.GroupScheme.Tate.MarkedCharacterValuation
import Lib.GroupScheme.Tate.ParamsJacobian
import Lib.GroupScheme.Tate.IdempotentFactor
import Lib.GroupScheme.Tate.MarkedParameters
import Lib.GroupScheme.Tate.FormalInverse
import Lib.GroupScheme.Tate.LimitEndomorphism
import Lib.GroupScheme.Tate.LeadingCoefficient
import Lib.GroupScheme.Tate.CarryWeightMinimum
import Mathlib

/-!
# The logarithmic differential of the character on a tangent eigenvector

This file proves equation (5) of `h1-full-proof-audit.md` §3: the logarithmic differential of an
integral character, paired with a tangent eigenvector, has valuation `G_s = 1/(p−1) − ρ_s` plus
the valuation of the pairing of the generator; from series identities on any formal chart and
the cyclic basis of the cotangent lattice.

Let `K` be a complete field with an ultrametric norm, `‖p‖ = p⁻¹`. On a chart with the finite
set of coordinates `ι` we are given three commuting integral families `Sε`, `Sπ`, `Sp` with zero
constant terms (the limit endomorphism, the multiplication by the uniformiser and the
multiplication by `p`), a primitive root of unity `ζ` of order `p ^ h - 1` and generators `hgen`.
The *cyclic rows* are the gradients of the marked parameters
`X_(s,i) = fourier(h_s) ∘ Sπ^{∘i}`; they form the matrix `cyclicRows`. The cyclic-basis
hypothesis is an integral matrix `Vw` with `cyclicRows * Vw = 1` and
`Vw * cyclicRows = (jac Sε) ^ (p ^ h - 1)`: the cyclic rows are a basis of the image of the
idempotent `(jac Sε) ^ (p ^ h - 1)` on the cotangent lattice, with the dual basis `Vw`.

No complement is assumed: the complementary idempotent `1 - Vw * cyclicRows` is integral, so it
factors through a free module over the unit ball, and this gives the complement linear forms of
the marked parameters and an integral two-sided inverse of their Jacobian.

## Main results

* `cyclicRows`: the matrix of the gradients of the marked parameters `X_(s,i)`.
* `norm_cyclicRows_le`: the cyclic rows are integral.
* `exists_complement`: the complement linear forms `U'` and the integral two-sided inverse `J'`
  of the Jacobian of the marked parameters, whose columns `(s, i)` are the columns of `Vw`.
* `norm_jac_character_mul_dualRow`: the norms of the linear coefficients of the character paired
  with the columns of `Vw`.
* `norm_jac_character_eigenvector`: equation (5), the norm of the pairing of the linear
  coefficients of the character with a tangent eigenvector.
-/

open MvPowerSeries Matrix

open Tate.FormalInverse Tate.MarkedParameters Tate.Evaluation Tate.LeadingCoefficient
  Tate.CarryWeightMinimum Tate.IdempotentFactor Tate.MarkedCharacterValuation
  Tate.ParamsJacobian

open Tate.LimitEndomorphism (iter constantCoeff_iter norm_coeff_iter_le)

namespace Tate.CharacterEigenvector

variable {K : Type*} [NormedField K] {ι : Type*} {h : ℕ} {d : ℕ → ℕ}

/-- The cyclic rows: the gradients of the marked parameters `X_(s,i) = fourier(h_s) ∘ Sπ^{∘i}`. -/
noncomputable def cyclicRows (Sε Sπ : ι → MvPowerSeries ι K) (ζ : K) (p : ℕ)
    (hgen : Fin h → MvPowerSeries ι K) : Matrix (Coord h d) ι K :=
  Matrix.of fun x z ↦ coeff (Finsupp.single z 1)
    ((MarkedParameters.fourier Sε ζ (p ^ h) (p ^ (x.1 : ℕ)) (hgen x.1)).subst (iter Sπ (x.2 : ℕ)))

/-- The cyclic rows are integral, if `Sε`, `Sπ` and the generators are integral, `Sε` and `Sπ`
have zero constant terms, `ζ ^ (p ^ h - 1) = 1` and `p ^ h - 1` has norm `1`. -/
theorem norm_cyclicRows_le [IsUltrametricDist K] [Finite ι] {Sε Sπ : ι → MvPowerSeries ι K}
    (hSε : ∀ i a, ‖coeff a (Sε i)‖ ≤ 1) (hSε0 : ∀ i, constantCoeff (Sε i) = 0)
    (hSπ : ∀ i a, ‖coeff a (Sπ i)‖ ≤ 1) (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0) {ζ : K} {p : ℕ}
    (hq2 : 2 ≤ p ^ h) (hζq : ζ ^ (p ^ h - 1) = 1) (hqK : ‖((p ^ h - 1 : ℕ) : K)‖ = 1)
    {hgen : Fin h → MvPowerSeries ι K} (hgen1 : ∀ s a, ‖coeff a (hgen s)‖ ≤ 1) (x : Coord h d)
    (z : ι) : ‖cyclicRows (d := d) Sε Sπ ζ p hgen x z‖ ≤ 1 :=
  norm_coeff_subst_le (norm_coeff_iter_le hSπ hSπ0 _) (constantCoeff_iter hSπ0 _)
    (norm_coeff_fourier_le hSε hSε0 hq2 hζq hqK _ (hgen1 x.1)) _

/-- **The complement of the cyclic basis.** Let the cyclic rows have an integral matrix `Vw` with
`cyclicRows * Vw = 1` and `Vw * cyclicRows = (jac Sε) ^ (p ^ h - 1)`. Then there are a natural
number `r`, integral complement linear forms `U'` (`r` rows) and an integral matrix `J'` such
that `J'` is a two-sided inverse of the Jacobian of the marked parameters `Φ = params …` built
with `U'`; the columns `(s, i)` of `J'` are the columns of `Vw`, and the block of the matrix of
`Sπ` on the new basis at the coordinates `(s, i)` is `cyclicRows * jac Sπ * Vw`. -/
theorem exists_complement [IsUltrametricDist K] [Fintype ι] [DecidableEq ι]
    {Sε Sπ : ι → MvPowerSeries ι K}
    (hSε : ∀ i a, ‖coeff a (Sε i)‖ ≤ 1) (hSε0 : ∀ i, constantCoeff (Sε i) = 0)
    (hSπ : ∀ i a, ‖coeff a (Sπ i)‖ ≤ 1) (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0) {ζ : K} {p : ℕ}
    (hq2 : 2 ≤ p ^ h) (hζq : ζ ^ (p ^ h - 1) = 1) (hqK : ‖((p ^ h - 1 : ℕ) : K)‖ = 1)
    {hgen : Fin h → MvPowerSeries ι K} (hgen1 : ∀ s a, ‖coeff a (hgen s)‖ ≤ 1)
    {Vw : Matrix ι (Coord h d) K} (hVw : ∀ i j, ‖Vw i j‖ ≤ 1)
    (hUV : cyclicRows (d := d) Sε Sπ ζ p hgen * Vw = 1)
    (hVU : Vw * cyclicRows (d := d) Sε Sπ ζ p hgen = jac Sε ^ (p ^ h - 1)) :
    ∃ (r : ℕ) (U' : Matrix (Fin r) ι K) (J' : Matrix ι (Coord h d ⊕ Fin r) K),
      (∀ y z, ‖U' y z‖ ≤ 1) ∧ (∀ i j, ‖J' i j‖ ≤ 1) ∧
      jac (params (d := d) Sε Sπ ζ (p ^ h) (fun s : Fin h ↦ p ^ (s : ℕ)) hgen U') * J' = 1 ∧
      J' * jac (params (d := d) Sε Sπ ζ (p ^ h) (fun s : Fin h ↦ p ^ (s : ℕ)) hgen U') = 1 ∧
      (∀ z x, J' z (Sum.inl x) = Vw z x) ∧
      ∀ x y : Coord h d,
        (jac (params (d := d) Sε Sπ ζ (p ^ h) (fun s : Fin h ↦ p ^ (s : ℕ)) hgen U') * jac Sπ *
          J') (Sum.inl x) (Sum.inl y) = (cyclicRows (d := d) Sε Sπ ζ p hgen * jac Sπ * Vw) x y := by
  have hUw : ∀ x z, ‖cyclicRows (d := d) Sε Sπ ζ p hgen x z‖ ≤ 1 :=
    norm_cyclicRows_le hSε hSε0 hSπ hSπ0 hq2 hζq hqK hgen1
  -- the complementary idempotent is integral
  have hint : ∀ i j, ‖(1 - Vw * cyclicRows (d := d) Sε Sπ ζ p hgen : Matrix ι ι K) i j‖ ≤ 1 := by
    intro i j
    rw [Matrix.sub_apply]
    refine Tate.LimitEndomorphism.norm_sub_le_of_le ?_ ?_
    · rw [Matrix.one_apply]
      split_ifs
      · rw [norm_one]
      · rw [norm_zero]
        exact zero_le_one
    · rw [Matrix.mul_apply]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ ↦ ?_
      rw [norm_mul]
      exact (mul_le_mul (hVw i x) (hUw x j) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have he : Vw * cyclicRows (d := d) Sε Sπ ζ p hgen * (Vw * cyclicRows (d := d) Sε Sπ ζ p hgen) =
      Vw * cyclicRows (d := d) Sε Sπ ζ p hgen := by
    rw [Matrix.mul_assoc, mul_idempotent_eq _ _ hUV]
  have hidem : (1 - Vw * cyclicRows (d := d) Sε Sπ ζ p hgen) *
        (1 - Vw * cyclicRows (d := d) Sε Sπ ζ p hgen) =
      1 - Vw * cyclicRows (d := d) Sε Sπ ζ p hgen := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, he, sub_self, sub_zero]
  obtain ⟨r, U', V', hU', hV', hU'V', hV'U'⟩ := exists_integral_factor _ hint hidem
  -- the Jacobian of the marked parameters
  have hjac : jac (params (d := d) Sε Sπ ζ (p ^ h) (fun s : Fin h ↦ p ^ (s : ℕ)) hgen U') =
      Matrix.of (Sum.elim (cyclicRows (d := d) Sε Sπ ζ p hgen) U') := by
    ext (x | y) z
    · rfl
    · have hU := congrFun (congrFun
        (mul_one_sub_idempotent_eq (Vw * cyclicRows (d := d) Sε Sπ ζ p hgen) U' V' hU'V' hV'U') y) z
      rw [hVU, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply] at hU
      have hI : jac (iter Sε (p ^ h - 1)) = jac Sε ^ (p ^ h - 1) := jac_iter hSε0 _
      show coeff (Finsupp.single z 1) (killed Sε (p ^ h) (∑ z', C (U' y z') * X z')) = U' y z
      unfold killed
      rw [map_sub, coeff_single_subst (constantCoeff_iter hSε0 (p ^ h - 1)), hI,
        coeff_single_sum_C_mul_X]
      simp only [coeff_single_sum_C_mul_X]
      exact hU
  have hblock := block_inverse (cyclicRows (d := d) Sε Sπ ζ p hgen) Vw U' V' hUV hU'V' hV'U'
  refine ⟨r, U', Matrix.of fun z ↦ Sum.elim (Vw z) (V' z), hU', fun i j ↦ ?_, ?_, ?_,
    fun _ _ ↦ rfl, fun x y ↦ ?_⟩
  · cases j with
    | inl x => exact hVw i x
    | inr y => exact hV' i y
  · rw [hjac]
    exact hblock.1
  · rw [hjac]
    exact hblock.2
  · rw [hjac]
    rfl

section Main

variable {p ram : ℕ} [IsUltrametricDist K] [CompleteSpace K] [hp : Fact p.Prime]

/-- **Equation (5) before the pairing with the eigenvector, on the cyclic basis.** Let `Sε`,
`Sπ`, `Sp` be commuting integral families without constant terms on a chart with the coordinates
`ι` (`Sε^{∘ p^h} = Sε`, the linear part of `Sp` is `p`), `ζ` a primitive root of unity of order
`p ^ h - 1`, and let the cyclic rows have the integral dual basis `Vw`
(`cyclicRows * Vw = 1`, `Vw * cyclicRows = (jac Sε) ^ (p ^ h - 1)`), the last rows of the matrix
`cyclicRows * jac Sπ * Vw` of `Sπ` on the cyclic basis having the norms of an Eisenstein matrix.
Let `ξ` be a point killed by `Sπ` and fixed by `Sε^{∘(p^h-1)}`, at which the eigen-series of the
generators have the values `ζ ^ (p ^ s k) · xs s` with `‖xs s‖ = p ^ (-ρ s)`, and let `χ` be an
integral series with constant term `1`, `χ ∘ Sp = χ ^ p`, whose value at `ξ` is a non-trivial
`p`-th root of unity. Then the row of the linear coefficients of `χ` times the column `(s, 0)`
of `Vw` has norm `p ^ (-(1 / (p - 1) - ρ s))`, and times the column `(s, i)`, `i > 0`, has norm
below `p ^ (-(1 / (p - 1) - ρ s - i / ram))`. -/
theorem norm_jac_character_mul_dualRow (hh : 0 < h) (hram : 0 < ram)
    (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) {ϖ : K} (hϖ : ϖ ^ (p - 1) = -(p : K))
    {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    [Fintype ι] [DecidableEq ι]
    -- (a) the three endomorphisms
    {Sε Sπ Sp : ι → MvPowerSeries ι K}
    (hSε : ∀ i a, ‖coeff a (Sε i)‖ ≤ 1) (hSε0 : ∀ i, constantCoeff (Sε i) = 0)
    (hSπ : ∀ i a, ‖coeff a (Sπ i)‖ ≤ 1) (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0)
    (hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1) (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hεq : iter Sε (p ^ h) = Sε)
    (hπε : ∀ i, (Sπ i).subst Sε = (Sε i).subst Sπ)
    (hpε : ∀ i, (Sp i).subst Sε = (Sε i).subst Sp)
    (hpπ : ∀ i, (Sp i).subst Sπ = (Sπ i).subst Sp)
    (hSplin : ∀ i j, coeff (Finsupp.single j 1) (Sp i) = if j = i then (p : K) else 0)
    -- (b) the root of unity
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    -- (c) the generators
    {hgen : Fin h → MvPowerSeries ι K} (hgen1 : ∀ s a, ‖coeff a (hgen s)‖ ≤ 1)
    (hgen0 : ∀ s, constantCoeff (hgen s) = 0)
    -- (d) the cyclic basis of the cotangent lattice
    {Vw : Matrix ι (Coord h d) K} (hVw : ∀ i j, ‖Vw i j‖ ≤ 1)
    (hUV : cyclicRows (d := d) Sε Sπ ζ p hgen * Vw = 1)
    (hVU : Vw * cyclicRows (d := d) Sε Sπ ζ p hgen = jac Sε ^ (p ^ h - 1))
    -- (e) the last rows of the matrix of `Sπ` on the cyclic basis
    (hrow : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖(cyclicRows (d := d) Sε Sπ ζ p hgen * jac Sπ * Vw) x y‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hrow0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖(cyclicRows (d := d) Sε Sπ ζ p hgen * jac Sπ * Vw) x y‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    -- (f) the character
    {χ : MvPowerSeries ι K} (hχ1 : ∀ a, ‖coeff a χ‖ ≤ 1) (hχ0 : constantCoeff χ = 1)
    (hχp : χ.subst Sp = χ ^ p)
    -- (g) the point
    {ξ : ι → K} (hξ : ∀ z, ‖ξ z‖ < 1) (hξπ : ∀ i, eval ξ (Sπ i) = 0)
    (hξε : ∀ i, eval ξ (iter Sε (p ^ h - 1) i) = ξ i)
    {xs : Fin h → K}
    (hxs : ∀ s : Fin h, 0 < d s → ‖xs s‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ)))
    (hgenξ : ∀ s : Fin h, 0 < d s → ∀ k,
      eval ξ ((hgen s).subst (iter Sε k)) = ζ ^ (p ^ (s : ℕ) * k) * xs s)
    {ζp : K} (hζp1 : ζp ≠ 1) (hζpp : ζp ^ p = 1) (hχξ : eval ξ χ = ζp) :
    (∀ x : Coord h d, (x.2 : ℕ) = 0 →
        ‖∑ z, coeff (Finsupp.single z 1) χ * Vw z x‖ =
          (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
            ((New.CarryWeight.radius p h (rowCost d ram) (x.1 : ℕ) : ℚ) : ℝ)))) ∧
      ∀ x : Coord h d, (x.2 : ℕ) ≠ 0 →
        ‖∑ z, coeff (Finsupp.single z 1) χ * Vw z x‖ <
          (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
            ((New.CarryWeight.radius p h (rowCost d ram) (x.1 : ℕ) : ℚ) : ℝ) -
              ((x.2 : ℕ) : ℝ) / (ram : ℝ))) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hpK1 : ‖(p : K)‖ < 1 := by
    rw [hpK]
    exact inv_lt_one_of_one_lt₀ hp1
  have hq2 : 2 ≤ p ^ h := hp2.trans (Nat.le_self_pow hh.ne' p)
  have hqK : ‖((p ^ h - 1 : ℕ) : K)‖ = 1 := norm_natCast_pow_sub_one (by omega) hh hpK1
  obtain ⟨r, U', J', hU', hJ', hJ1, hJ2, hcol, hblock⟩ :=
    exists_complement hSε hSε0 hSπ hSπ0 hq2 hζ.pow_eq_one hqK hgen1 hVw hUV hVU
  have key := norm_jac_character_mul_dual hh hram hpK hϖ hπ hSε hSε0 hSπ hSπ0 hSp hSp0 hεq hπε
    hpε hpπ hSplin hζ hgen1 hgen0 hU' hJ' hJ1 hJ2
    (fun x y hx hy ↦ le_of_eq_of_le (congrArg norm (hblock x y)) (hrow x y hx hy))
    (fun x y hx hy hy0 ↦ (congrArg norm (hblock x y)).trans (hrow0 x y hx hy hy0))
    hχ1 hχ0 hχp hξ hξπ hξε hxs hgenξ hζp1 hζpp hχξ
  simp only [hcol] at key
  exact key

/-- **Equation (5) of `h1-full-proof-audit.md` §3.** In the setting of
`norm_jac_character_mul_dualRow`, let `s` be an occupied row and `v` a tangent vector which is
an eigenvector of the Jacobian of `Sπ` for an eigenvalue `θ` with `‖θ‖ = ‖π0‖` and an
eigenvector of the Jacobian of `Sε` for the eigenvalue `ζ ^ p ^ s`. Then the pairing of the
linear coefficients of the character `χ` with `v` has the norm of the pairing of the linear
coefficients of the generator of the row `s` with `v`, times `p ^ (-(1 / (p - 1) - ρ s))`. -/
theorem norm_jac_character_eigenvector (hh : 0 < h) (hram : 0 < ram)
    (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) {ϖ : K} (hϖ : ϖ ^ (p - 1) = -(p : K))
    {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    [Fintype ι] [DecidableEq ι]
    -- (a) the three endomorphisms
    {Sε Sπ Sp : ι → MvPowerSeries ι K}
    (hSε : ∀ i a, ‖coeff a (Sε i)‖ ≤ 1) (hSε0 : ∀ i, constantCoeff (Sε i) = 0)
    (hSπ : ∀ i a, ‖coeff a (Sπ i)‖ ≤ 1) (hSπ0 : ∀ i, constantCoeff (Sπ i) = 0)
    (hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1) (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hεq : iter Sε (p ^ h) = Sε)
    (hπε : ∀ i, (Sπ i).subst Sε = (Sε i).subst Sπ)
    (hpε : ∀ i, (Sp i).subst Sε = (Sε i).subst Sp)
    (hpπ : ∀ i, (Sp i).subst Sπ = (Sπ i).subst Sp)
    (hSplin : ∀ i j, coeff (Finsupp.single j 1) (Sp i) = if j = i then (p : K) else 0)
    -- (b) the root of unity
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    -- (c) the generators
    {hgen : Fin h → MvPowerSeries ι K} (hgen1 : ∀ s a, ‖coeff a (hgen s)‖ ≤ 1)
    (hgen0 : ∀ s, constantCoeff (hgen s) = 0)
    -- (d) the cyclic basis of the cotangent lattice
    {Vw : Matrix ι (Coord h d) K} (hVw : ∀ i j, ‖Vw i j‖ ≤ 1)
    (hUV : cyclicRows (d := d) Sε Sπ ζ p hgen * Vw = 1)
    (hVU : Vw * cyclicRows (d := d) Sε Sπ ζ p hgen = jac Sε ^ (p ^ h - 1))
    -- (e) the last rows of the matrix of `Sπ` on the cyclic basis
    (hrow : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 →
      ‖(cyclicRows (d := d) Sε Sπ ζ p hgen * jac Sπ * Vw) x y‖ ≤ ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    (hrow0 : ∀ x y : Coord h d, (x.2 : ℕ) + 1 = d x.1 → (y.1 : ℕ) = x.1 → (y.2 : ℕ) = 0 →
      ‖(cyclicRows (d := d) Sε Sπ ζ p hgen * jac Sπ * Vw) x y‖ = ‖π0‖ ^ (d x.1 - (y.2 : ℕ)))
    -- (f) the character
    {χ : MvPowerSeries ι K} (hχ1 : ∀ a, ‖coeff a χ‖ ≤ 1) (hχ0 : constantCoeff χ = 1)
    (hχp : χ.subst Sp = χ ^ p)
    -- (g) the point
    {ξ : ι → K} (hξ : ∀ z, ‖ξ z‖ < 1) (hξπ : ∀ i, eval ξ (Sπ i) = 0)
    (hξε : ∀ i, eval ξ (iter Sε (p ^ h - 1) i) = ξ i)
    {xs : Fin h → K}
    (hxs : ∀ s : Fin h, 0 < d s → ‖xs s‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ)))
    (hgenξ : ∀ s : Fin h, 0 < d s → ∀ k,
      eval ξ ((hgen s).subst (iter Sε k)) = ζ ^ (p ^ (s : ℕ) * k) * xs s)
    {ζp : K} (hζp1 : ζp ≠ 1) (hζpp : ζp ^ p = 1) (hχξ : eval ξ χ = ζp)
    -- (h) the tangent eigenvector
    (s : Fin h) (hd : 0 < d s) (v : ι → K) (θ : K) (hπv : jac Sπ *ᵥ v = θ • v)
    (hθ : ‖θ‖ = ‖π0‖) (hεv : jac Sε *ᵥ v = (ζ ^ p ^ (s : ℕ)) • v) :
    ‖∑ z, coeff (Finsupp.single z 1) χ * v z‖ =
      ‖∑ z, coeff (Finsupp.single z 1) (hgen s) * v z‖ *
        (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
          ((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ))) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hpK1 : ‖(p : K)‖ < 1 := by
    rw [hpK]
    exact inv_lt_one_of_one_lt₀ hp1
  have hq2 : 2 ≤ p ^ h := hp2.trans (Nat.le_self_pow hh.ne' p)
  have hqK : ‖((p ^ h - 1 : ℕ) : K)‖ = 1 := norm_natCast_pow_sub_one (by omega) hh hpK1
  have hqK0 : ((p ^ h - 1 : ℕ) : K) ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hqK
    exact zero_ne_one hqK
  obtain ⟨r, U', J', -, -, -, hJ2, hcol, -⟩ :=
    exists_complement hSε hSε0 hSπ hSπ0 hq2 hζ.pow_eq_one hqK hgen1 hVw hUV hVU
  have key := norm_jac_character_mul_dualRow hh hram hpK hϖ hπ hSε hSε0 hSπ hSπ0 hSp hSp0 hεq
    hπε hpε hpπ hSplin hζ hgen1 hgen0 hVw hUV hVU hrow hrow0 hχ1 hχ0 hχp hξ hξπ hξε hxs hgenξ
    hζp1 hζpp hχξ
  have hB0 : ‖∑ z, coeff (Finsupp.single z 1) χ * J' z (Sum.inl ⟨s, ⟨0, hd⟩⟩)‖ =
      (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
        ((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ))) := by
    simp only [hcol]
    exact key.1 ⟨s, ⟨0, hd⟩⟩ rfl
  have hlt : ∀ i : Fin (d s), (i : ℕ) ≠ 0 →
      ‖∑ z, coeff (Finsupp.single z 1) χ * J' z (Sum.inl ⟨s, i⟩)‖ * ‖π0‖ ^ (i : ℕ) <
        (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
          ((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ))) := by
    intro i hi
    have h2 : ‖∑ z, coeff (Finsupp.single z 1) χ * Vw z ⟨s, i⟩‖ <
        (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
          ((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ) -
            ((i : ℕ) : ℝ) / (ram : ℝ))) := key.2 ⟨s, i⟩ hi
    have hπi : ‖π0‖ ^ (i : ℕ) = (p : ℝ) ^ (-(1 / (ram : ℝ)) * ((i : ℕ) : ℝ)) := by
      rw [hπ, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    have hpos : 0 < ‖π0‖ ^ (i : ℕ) := by
      rw [hπi]
      exact Real.rpow_pos_of_pos hp0 _
    simp only [hcol]
    refine (mul_lt_mul_of_pos_right h2 hpos).trans_eq ?_
    rw [hπi, ← Real.rpow_add hp0]
    congr 1
    ring
  exact norm_sum_mul_eq hSε0 hSπ0 hp2 hζ hqK0 hgen0 hπv hεv hJ2
    (fun z ↦ coeff (Finsupp.single z 1) χ) hd (Real.rpow_pos_of_pos hp0 _) hθ hB0 hlt

end Main

end Tate.CharacterEigenvector
