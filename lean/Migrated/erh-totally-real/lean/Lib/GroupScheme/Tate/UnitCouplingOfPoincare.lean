import Lib.GroupScheme.Tate.TowerUnit
import Lib.GroupScheme.Tate.PartialEvaluation
import Lib.GroupScheme.Tate.PoincareDefect
import Lib.GroupScheme.Tate.MarkedDefectChart
import Lib.General.NumberTheory.CarryWeight
import Lib.GroupScheme.Tate.ScaledMulPi
import Lib.GroupScheme.Tate.DefectWeight
import Lib.GroupScheme.Tate.Evaluation
import Lib.GroupScheme.Tate.MarkedCharacterValuation
import Mathlib

/-!
# The unit coupling from the Poincaré function, both primes together (node H1.G4)

This file assembles five finished theorems into the unit coupling (9) of
`h1-full-proof-audit.md` §5, with the logarithmic derivative `hy P v` of the Poincaré function
`P` in the place of the series `hy` of `Tate.MarkedDefectChart.isLeastDegUnit_of_chart`, and
with its three hypotheses on that series (`hy0`, `hD`, `hunit`) derived:

* `Tate.PoincareDefect.unit_of_poincare`: the two-variable unit `Vu` of `P` is `1` on both axes
  and satisfies the relation of a tower; the defect `p · hy − hy ∘ [p]` is minus the combination
  of the linear slices of `Vu`;
* `Tate.PartialEvaluation.tower_of_unit`: the tower data of `Vu` along a tower of points;
* `Tate.TowerUnit.norm_dlog_tower`: the valuation of the defect at the kernel point (the side of
  the prime `x`);
* `Tate.PoincareDefect.norm_coeff_defect_le`: the defect is integral;
* `Tate.MarkedDefectChart.isLeastDegUnit_of_chart`: the unit coupling on a diagonalising chart
  (the side of the conjugate prime `y`).

## The hypotheses of `isLeastDegUnit_of_poincare`

One chart `ι` of the formal group over a complete ultrametric normed field `K` of
characteristic `0`; common to both primes are `p`, `h`, `ram`, the family `Sp` of multiplication
by `p` (integral, without constant terms, with the linear part `p`) and the uniformiser `π0`.

* (X) The side of the first prime: all hypotheses of `Tate.TowerUnit.norm_dlog_tower` except the
  tower and the pairing. These are the endomorphisms `Sεx`, `Sπx` with the root of unity `ζx`,
  the homogeneous generators `hgen`, the eigenbasis `V`, `W` with the labels `lab` and the
  eigenvalues `θ`, the cotangent presentation `𝒩` of the kernel, the kernel point `ξx`, the
  marks `d`, and a column `k` of the eigenbasis with the label `some s`, integral and on which
  the differential of `hgen s` is a unit.
* (P) The Poincaré function: a series `P(x, y)`, symmetric and with `P(x, 0) = 1`, and the
  two-variable unit `Vu = P(x, [p] y) / P(x, y) ^ p`. **Geometric input**: `Vu` is integral
  (`hVu`).
* (T) **Geometric input**: the tower `y m` of points with `y 0 = 0` and `[p] (y (m + 1)) = y m`.
* (N) **Geometric input**: `Vu(ξx, y 1) ≠ Vu(y 1, ξx)`, that is, the commutator pairing of the
  two kernel points `ξx` and `y 1` is not `1`.
* (Y) The side of the conjugate prime: the hypotheses of
  `Tate.MarkedDefectChart.isLeastDegUnit_of_chart` with the marks `dbar`, the endomorphisms
  `Sεy`, `Sπy` with the root of unity `ζy`, the coordinates `Φ`, `Ψ`, the point `y 1`, the
  scales `t`, the occupied row `s₀` whose next `dd` rows are unoccupied, the scalar `cj` and the
  exponential `Eg`; for the series `hy P (fun z ↦ V z k)`. The hypotheses `hy0`, `hD`, `hunit`
  of that theorem are not assumed. **Geometric input**: the adjoint comparison `hg`, that is,
  `hy ∘ Sεy − ζy ^ p ^ (s₀ + dd) · hy` is integral.
* (D) The duality of the marks, `d r + dbar r = ram` for `r < h`, and the row of the column `k`:
  `s = (s₀ + dd) % h`.

## Results

* `radius_compl_eq`: the radii of the complementary marking of `dbar` are the radii of `d`.
* `norm_cj_eq`: the duality `‖cj‖ = p ^ (1 / (p - 1) - ρ (s₀ + dd))`, `ρ` the radii of `d`.
* `isLeastDegUnit_of_poincare`: the main theorem.
-/

open MvPowerSeries Matrix

open Tate.FormalInverse Tate.MarkedParameters Tate.DiagonalCommutant Tate.Evaluation
  Tate.LeadingCoefficient Tate.CarryWeightMinimum Tate.ScaledMulPi Tate.OccupiedRows
  Tate.MarkedCharacterValuation Tate.ParamsJacobian Tate.PartialEvaluation

open Tate.LimitEndomorphism (iter)

namespace Tate.UnitCouplingOfPoincare

/-! ### The duality of the radii -/

/-- If the marks `d` and `dbar` are complementary (`d r + dbar r = ram` for `r < h`), the radii
of the complementary marking `1 - rowCost dbar ram` are the radii of the marking
`rowCost d ram`. -/
theorem radius_compl_eq {p h ram : ℕ} {d dbar : ℕ → ℕ} (hh : 0 < h) (hram : 0 < ram)
    (hdual : ∀ r < h, d r + dbar r = ram) (i : ℕ) :
    New.CarryWeight.radius p h (fun r ↦ 1 - rowCost dbar ram r) i =
      New.CarryWeight.radius p h (rowCost d ram) i := by
  unfold New.CarryWeight.radius
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hr : (ram : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hram.ne'
  have hd : (d ((i + a + 1) % h) : ℚ) + (dbar ((i + a + 1) % h) : ℚ) = (ram : ℚ) := by
    exact_mod_cast hdual _ (Nat.mod_lt (i + a + 1) hh)
  have hc : (1 : ℚ) - rowCost dbar ram ((i + a + 1) % h) = rowCost d ram ((i + a + 1) % h) := by
    unfold rowCost
    rw [eq_div_iff hr, sub_mul, div_mul_cancel₀ _ hr]
    linarith
  show _ * (1 - rowCost dbar ram ((i + a + 1) % h)) = _
  rw [hc]

/-- **The duality of the scalar `cj`.** Let the marks `d` and `dbar` be complementary, let `s₀`
be an occupied row of `dbar` whose next `dd` rows are unoccupied, and let `cj` be a scalar with
`‖cj‖ · ‖lam (s₀, 0)‖ ^ p ^ dd = 1` (the scales `t` having the norms of the radii of `dbar`).
Then `‖cj‖ = p ^ (1 / (p - 1) - ρ ((s₀ + dd) % h))`, where `ρ` are the radii of `d`. -/
theorem norm_cj_eq {p h ram : ℕ} {d dbar : ℕ → ℕ} {K : Type*} [NormedField K] (hp : 2 ≤ p)
    (hh : 0 < h) (hram : 0 < ram) {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    {t : ℕ → K} (ht : ∀ s < h, 0 < dbar s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar ram) s : ℚ) : ℝ)))
    {s₀ : Occ h dbar} {dd : ℕ}
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → dbar (((s₀.1 : ℕ) + n) % h) = 0)
    {cj : K} (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1)
    (hdual : ∀ r < h, d r + dbar r = ram) :
    ‖cj‖ = (p : ℝ) ^ (1 / ((p : ℝ) - 1) -
      ((New.CarryWeight.radius p h (rowCost d ram) (((s₀.1 : ℕ) + dd) % h) : ℚ) : ℝ)) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  -- the norm of the scaling factor
  have hl : ‖lam t π0 (top s₀)‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar ram) (s₀.1 : ℕ) : ℚ) : ℝ)) := by
    have h0 : (((top s₀).2 : ℕ) : ℚ) = 0 := Nat.cast_zero
    rw [norm_lam hp hπ ht (top s₀), h0, zero_mul, add_zero]
    rfl
  -- the rational identity
  have hun : ∀ e < dd, rowCost dbar ram (((s₀.1 : ℕ) + e + 1) % h) = 0 := fun e he ↦ by
    have h0 : dbar (((s₀.1 : ℕ) + e + 1) % h) = 0 := hfree (e + 1) (by omega) (by omega)
    unfold rowCost
    rw [h0, Nat.cast_zero, zero_div]
  have hq : (p : ℚ) ^ dd * New.CarryWeight.radius p h (rowCost dbar ram) (s₀.1 : ℕ) +
      New.CarryWeight.radius p h (rowCost d ram) (((s₀.1 : ℕ) + dd) % h) =
        1 / ((p : ℚ) - 1) := by
    have h1 := New.CarryWeight.pow_mul_radius_add_radius_compl hp hh (rowCost dbar ram)
      (s₀.1 : ℕ) dd hun
    rw [radius_compl_eq hh hram hdual] at h1
    rw [New.CarryWeight.radius_mod]
    exact h1
  have hqR : (p : ℝ) ^ dd *
      ((New.CarryWeight.radius p h (rowCost dbar ram) (s₀.1 : ℕ) : ℚ) : ℝ) =
      1 / ((p : ℝ) - 1) -
        ((New.CarryWeight.radius p h (rowCost d ram) (((s₀.1 : ℕ) + dd) % h) : ℚ) : ℝ) := by
    have h1 := congrArg (Rat.cast : ℚ → ℝ) hq
    push_cast at h1
    linarith
  have hpow : ‖lam t π0 (top s₀)‖ ^ p ^ dd = ((p : ℝ) ^ ((p : ℝ) ^ dd *
      ((New.CarryWeight.radius p h (rowCost dbar ram) (s₀.1 : ℕ) : ℚ) : ℝ)))⁻¹ := by
    rw [hl, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_neg hp0.le]
    congr 1
    push_cast
    ring
  rw [hpow] at hcj
  rw [← hqR]
  exact (mul_inv_eq_one₀ (Real.rpow_pos_of_pos hp0 _).ne').mp hcj

/-! ### The main theorem -/

/-- **The unit coupling from the Poincaré function, both primes together** (node H1.G4). In the
situation of `Tate.TowerUnit.norm_dlog_tower` for the first prime (marks `d`, kernel point `ξx`,
column `k` of the eigenbasis `V` with the label `some s`) and of
`Tate.MarkedDefectChart.isLeastDegUnit_of_chart` for the conjugate prime (marks `dbar`, kernel
point `y 1`, occupied row `s₀` whose next `dd` rows are unoccupied), on one chart with the same
family `Sp`, let `P(x, y)` be symmetric with `P(x, 0) = 1` such that the unit
`Vu = P(x, Sp(y)) / P(x, y) ^ p` is integral, let `y m` be a tower of points above `y 1`
(`y 0 = 0`, `Sp(y (m + 1)) = y m`) with `Vu(ξx, y 1) ≠ Vu(y 1, ξx)`, and let
`hy = hy P (fun z ↦ V z k)` satisfy the adjoint comparison (`hy ∘ Sεy − ζy ^ p ^ (s₀ + dd) · hy`
integral). Suppose that the marks are complementary (`d r + dbar r = ram`) and
`s = (s₀ + dd) % h`. Then the conclusion of `isLeastDegUnit_of_chart` holds for `hy`: the series
`H = cj · p · hs(lam · Eg(Z))`, with `hs` the restriction of `hy ∘ Ψ` to the slice of the marked
coordinates, is integral, its coefficient at `Z_(s₀,0) ^ p ^ dd` has norm one, every other
coefficient at an exponent of degree `≤ p ^ dd` has norm below one, and its coefficients at the
pure Frobenius powers along the chain of previous occupied rows have norm one. -/
theorem isLeastDegUnit_of_poincare {p h ram : ℕ} {d dbar : ℕ → ℕ} {K : Type*}
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [hp : Fact p.Prime]
    (hh : 0 < h) (hram : 0 < ram) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {ϖ : K} (hϖ : ϖ ^ (p - 1) = -(p : K))
    {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    {ι τ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ'] [DecidableEq τ']
    -- the multiplication by `p`, common to both primes
    {Sp : ι → MvPowerSeries ι K}
    (hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1) (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hSplin : ∀ i j, coeff (Finsupp.single j 1) (Sp i) = if j = i then (p : K) else 0)
    -- (X) the endomorphisms of the first prime
    {Sεx Sπx : ι → MvPowerSeries ι K}
    (hSεx : ∀ i a, ‖coeff a (Sεx i)‖ ≤ 1) (hSεx0 : ∀ i, constantCoeff (Sεx i) = 0)
    (hSπx : ∀ i a, ‖coeff a (Sπx i)‖ ≤ 1) (hSπx0 : ∀ i, constantCoeff (Sπx i) = 0)
    (hεqx : iter Sεx (p ^ h) = Sεx)
    (hπεx : ∀ i, (Sπx i).subst Sεx = (Sεx i).subst Sπx)
    (hpεx : ∀ i, (Sp i).subst Sεx = (Sεx i).subst Sp)
    (hpπx : ∀ i, (Sp i).subst Sπx = (Sπx i).subst Sp)
    {ζx : K} (hζx : IsPrimitiveRoot ζx (p ^ h - 1))
    -- (X) the generators, homogeneous for the limit endomorphism
    {hgen : Fin h → MvPowerSeries ι K} (hgen1 : ∀ s a, ‖coeff a (hgen s)‖ ≤ 1)
    (hgen0 : ∀ s, constantCoeff (hgen s) = 0)
    (hhom : ∀ s : Fin h, (hgen s).subst Sεx = C (ζx ^ p ^ (s : ℕ)) * hgen s)
    -- (X) the eigenbasis of the tangent space
    {κ : Type*} [Fintype κ] [DecidableEq κ] {V : Matrix ι κ K} {W : Matrix κ ι K}
    (hVW : V * W = 1) (hWV : W * V = 1) {lab : κ → Option (Fin h)} {θ : κ → K}
    (hεV : jac Sεx * V =
      V * Matrix.diagonal (EigenbasisFacts.eig ζx (fun s : Fin h ↦ p ^ (s : ℕ)) lab))
    (hπV : jac Sπx * V = V * Matrix.diagonal θ)
    (hcard : ∀ s : Fin h, (Finset.univ.filter fun k ↦ lab k = some s).card = d s)
    (hθ : ∀ k, lab k ≠ none → ‖θ k‖ = ‖π0‖)
    -- (X) the cotangent presentation of the kernel
    {𝒩 : Set (Matrix ι ι K)}
    (hK1 : ∀ ℓ : ι → K, (∀ z, ‖ℓ z‖ ≤ 1) → ∃ c : Fin h → K, (∀ s, ‖c s‖ ≤ 1) ∧
      ∃ (m : ℕ) (n : Fin m → Matrix ι ι K) (ℓs : Fin m → ι → K), (∀ j, n j ∈ 𝒩) ∧
        (∀ j z, ‖ℓs j z‖ ≤ 1) ∧ ℓ = ∑ s, c s • grad (hgen s) + ∑ j, ℓs j ᵥ* n j)
    (hK2 : ∀ n ∈ 𝒩, ∀ s : Fin h, ∃ B : Matrix ι ι K, (∀ i j, ‖B i j‖ ≤ 1) ∧
      n * CyclicBasis.proj (jac Sεx) ζx (p ^ h) (p ^ (s : ℕ)) =
        B * CyclicBasis.proj (jac Sεx) ζx (p ^ h) (p ^ (s : ℕ)) * jac Sπx)
    -- (X) the kernel point of the first prime
    {ξx : ι → K} (hξx : ∀ z, ‖ξx z‖ < 1) (hξxπ : ∀ i, eval ξx (Sπx i) = 0)
    (hξxε : ∀ i, eval ξx (iter Sεx (p ^ h - 1) i) = ξx i)
    (hxs : ∀ s : Fin h, 0 < d s → ‖eval ξx (hgen s)‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ)))
    (hξxp : ∀ i, eval ξx (Sp i) = 0)
    -- (X) the column of the eigenbasis
    (k : κ) (s : Fin h) (hk : lab k = some s) (hVk : ∀ z, ‖V z k‖ ≤ 1)
    (hgk : ‖∑ z, coeff (Finsupp.single z 1) (hgen s) * V z k‖ = 1)
    -- (P) the Poincaré function and its two-variable unit
    {P Vu : MvPowerSeries (ι ⊕ ι) K} (hPsym : swap P = P)
    (hP0 : ∀ a : ι →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0)
    (hVP : Vu * P ^ p =
      P.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Sp y)))
    (hVu : ∀ e, ‖coeff e Vu‖ ≤ 1)
    -- (T) the tower of points
    {y : ℕ → ι → K} (hy : ∀ m z, ‖y m z‖ < 1) (hy0 : y 0 = 0)
    (hyS : ∀ m i, eval (y (m + 1)) (Sp i) = y m i)
    -- (N) the pairing of the two kernel points is not trivial
    (hN : eval (Sum.elim ξx (y 1)) Vu ≠ eval (Sum.elim (y 1) ξx) Vu)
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
    -- (Y) the kernel point `y 1` of the conjugate prime
    (hyπ : ∀ i, eval (y 1) (Sπy i) = 0)
    (hinr : ∀ w, eval (y 1) (Φ (Sum.inr w)) = 0)
    (hynorm : ∀ x : Coord h dbar, (x.2 : ℕ) = 0 → ‖eval (y 1) (Φ (Sum.inl x))‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar ram) (x.1 : ℕ) : ℚ) : ℝ)))
    (hyzero : ∀ x : Coord h dbar, (x.2 : ℕ) ≠ 0 → eval (y 1) (Φ (Sum.inl x)) = 0)
    -- (Y) the scales
    {t : ℕ → K} (ht : ∀ s < h, 0 < dbar s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar ram) s : ℚ) : ℝ)))
    -- (Y) the target
    {s₀ : Occ h dbar} {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → dbar (((s₀.1 : ℕ) + n) % h) = 0)
    {cj : K} (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1) (hcjp : ‖cj * (p : K)‖ < 1)
    -- (Y) the adjoint comparison
    (hg : ∀ a, ‖coeff a ((PoincareDefect.hy P fun z ↦ V z k).subst Sεy -
      C (ζy ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * PoincareDefect.hy P fun z ↦ V z k)‖ ≤ 1)
    -- (Y) the exponential of the formal group in the scaled marked coordinates
    {Eg : Coord h dbar → MvPowerSeries (Coord h dbar) K}
    (hEg0 : ∀ x, constantCoeff (Eg x) = 0)
    (hEg1 : ∀ x x', coeff (Finsupp.single x' 1) (Eg x) = if x' = x then 1 else 0)
    (hEgfe : ∀ x, (scaled t π0 (restr (conj Φ Ψ Sp)) x).subst Eg =
      (Eg x).subst (fun x' ↦ C (p : K) * X x'))
    -- (D) the duality of the marks and the row of the column
    (hdual : ∀ r < h, d r + dbar r = ram) (hrow : (s : ℕ) = ((s₀.1 : ℕ) + dd) % h) :
    (∀ a, ‖coeff a (C (cj * (p : K)) * (rescale (lam t π0)
        (((PoincareDefect.hy P fun z ↦ V z k).subst Ψ).subst slice :
          MvPowerSeries (Coord h dbar) K)).subst Eg)‖ ≤ 1) ∧
      ‖coeff (Finsupp.single (top s₀) (p ^ dd)) (C (cj * (p : K)) * (rescale (lam t π0)
        (((PoincareDefect.hy P fun z ↦ V z k).subst Ψ).subst slice :
          MvPowerSeries (Coord h dbar) K)).subst Eg)‖ = 1 ∧
      (∀ β : Coord h dbar →₀ ℕ, β.degree ≤ (Finsupp.single (top s₀) (p ^ dd)).degree →
        β ≠ Finsupp.single (top s₀) (p ^ dd) →
        ‖coeff β (C (cj * (p : K)) * (rescale (lam t π0)
          (((PoincareDefect.hy P fun z ↦ V z k).subst Ψ).subst slice :
            MvPowerSeries (Coord h dbar) K)).subst Eg)‖ < 1) ∧
      ∀ n : ℕ, ‖coeff (Finsupp.single (top ((prevPerm : Equiv.Perm (Occ h dbar))^[n] s₀))
        (p ^ (dd + ∑ j ∈ Finset.range n, gap ((prevPerm : Equiv.Perm (Occ h dbar))^[j] s₀))))
        (C (cj * (p : K)) * (rescale (lam t π0)
          (((PoincareDefect.hy P fun z ↦ V z k).subst Ψ).subst slice :
            MvPowerSeries (Coord h dbar) K)).subst Eg)‖ = 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  -- the two-variable unit and its tower
  obtain ⟨hVx, hVy, hb, -, hdef⟩ := PoincareDefect.unit_of_poincare hPsym hP0 p hSp0 hVP
  obtain ⟨hVt, hVt0, hTt, hTt0, hTtz, hrel, hval, hlin⟩ :=
    tower_of_unit p hSp hSp0 hVu hVx hVy hb hy hy0 hyS
  -- the side of the first prime: the valuation of the defect at the kernel point
  have hN' : eval ξx (pev (y 1) Vu) ≠ eval ξx (pev (y 1) (swap Vu)) := by
    rw [(hval 1 ξx hξx).1, (hval 1 ξx hξx).2]
    exact hN
  have hX : ‖∑ z, coeff (Finsupp.single z 1) (pev (y 1) Vu) * V z k‖ =
      (p : ℝ) ^ (-(1 / ((p : ℝ) - 1) -
        ((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ))) :=
    TowerUnit.norm_dlog_tower hh hram hpK hϖ hπ hSεx hSεx0 hSπx hSπx0 hSp hSp0 hεqx hπεx hpεx
      hpπx hSplin hζx hgen1 hgen0 hhom hVW hWV hεV hπV hcard hθ hK1 hK2
      (Vt := fun m ↦ pev (y m) Vu) (Tt := fun m ↦ pev (y m) (swap Vu)) hVt hVt0 hTt hTt0 hTtz
      hrel hξx hξxπ hξxε hxs hξxp hN' k s hk hVk hgk
  -- the three derived hypotheses on the logarithmic derivative
  have hyP0 : constantCoeff (PoincareDefect.hy P fun z ↦ V z k) = 0 :=
    PoincareDefect.constantCoeff_hy hP0 _
  have hD : ∀ a, ‖coeff a (C (p : K) * (PoincareDefect.hy P fun z ↦ V z k) -
      (PoincareDefect.hy P fun z ↦ V z k).subst Sp)‖ ≤ 1 :=
    PoincareDefect.norm_coeff_defect_le hPsym hP0 hSp0 hVP hVu hVk
  have hdef' : C (p : K) * (PoincareDefect.hy P fun z ↦ V z k) -
      (PoincareDefect.hy P fun z ↦ V z k).subst Sp =
      C (-1 : K) * ∑ z, C (V z k) * sl (Finsupp.single z 1) Vu := by
    rw [map_neg, map_one, neg_one_mul]
    exact hdef _
  have hint : ∀ z a, ‖coeff a (C (V z k) * sl (Finsupp.single z 1) Vu)‖ ≤ 1 := fun z a ↦ by
    rw [coeff_C_mul, norm_mul]
    exact (mul_le_mul (hVk z) (norm_coeff_sl_le hVu _ a) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hev : eval (y 1) (C (p : K) * (PoincareDefect.hy P fun z ↦ V z k) -
      (PoincareDefect.hy P fun z ↦ V z k).subst Sp) =
      -∑ z, coeff (Finsupp.single z 1) (pev (y 1) Vu) * V z k := by
    rw [hdef', eval_C_mul, eval_finset_sum hint (hy 1), neg_one_mul]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun z _ ↦ ?_)
    rw [eval_C_mul, hlin 1 z, mul_comm]
  have hcjn := norm_cj_eq hp2 hh hram hπ ht hfree hcj hdual
  rw [← hrow] at hcjn
  have hunit : ‖cj * eval (y 1) (C (p : K) * (PoincareDefect.hy P fun z ↦ V z k) -
      (PoincareDefect.hy P fun z ↦ V z k).subst Sp)‖ = 1 := by
    rw [norm_mul, hev, norm_neg, hX, hcjn, Real.rpow_neg hp0.le]
    exact mul_inv_cancel₀ (Real.rpow_pos_of_pos hp0 _).ne'
  -- the side of the conjugate prime
  exact MarkedDefectChart.isLeastDegUnit_of_chart hh hram hpK hπ hSεy0 hSπy hSπy0 hSp hSp0 hπεy
    hpεy hpπy hSplin hζy hΦ hΦ0 hΨ hΨ0 hΦΨ hΨΦ hJ hE hshiftΦ hjrow hjrow0 (hy 1) hyπ hinr hynorm
    hyzero ht hdd hfree hcj hcjp hyP0 hD hg hunit hEg0 hEg1 hEgfe

end Tate.UnitCouplingOfPoincare
